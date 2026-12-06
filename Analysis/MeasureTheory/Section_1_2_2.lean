import Mathlib.Analysis.Calculus.ContDiff.Defs
import Analysis.MeasureTheory.Section_1_2_1

/-!
# Introduction to Measure Theory, Section 1.2.2: Lebesgue measurability

A companion to (the introduction to) Section 1.2.2 of the book "An introduction to Measure Theory".

-/

/-- Lemma 1.2.13(i) (Every open set is Lebesgue measurable). -/
theorem IsOpen.measurable {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsOpen E) : LebesgueMeasurable E := by
  -- Strategy: For any ε > 0, choose U = E itself
  -- Since E is already open, U \ E = E \ E = ∅, and m*(∅) = 0 ≤ ε
  intro ε hε
  -- Witness: U = E
  use E
  constructor
  · -- E is open (given)
    exact hE
  constructor
  · -- E ⊆ E (reflexivity)
    rfl
  · -- Show m*(E \ E) ≤ ε
    have h_empty : E \ E = ∅ := Set.sdiff_self
    rw [h_empty]
    have h_zero : Lebesgue_outer_measure (∅ : Set (EuclideanSpace' d)) = 0 :=
      Lebesgue_outer_measure.of_empty d
    rw [h_zero]
    exact le_of_lt hε

/-- Helper: For a finset of pairwise almost disjoint dyadic boxes, the outer measure of their
    union equals the sum of their volumes. -/
private lemma Lebesgue_outer_measure.sum_of_almost_disjoint_finset {d : ℕ} (_hd_pos : 0 < d)
    {t : Finset ℕ} {Q : ℕ → Box d} (_hQ_dyadic : ∀ i, (Q i).IsDyadic)
    (hQ : Pairwise (Function.onFun AlmostDisjoint Q)) :
    Lebesgue_outer_measure (⋃ i ∈ t, (Q i).toSet) = ∑ i ∈ t, ((Q i).volume : EReal) := by
  -- Direct proof using elementary set theory (avoids flawed union_of_separated approach)
  -- Convert to Fin (t.card) indexed boxes via Finset.equivFin
  let equiv := t.equivFin
  let B' : Fin t.card → Box d := fun i => Q (equiv.symm i).val
  -- Show the biUnion equals the iUnion over Fin t.card
  have h_eq : (⋃ i ∈ t, (Q i).toSet) = ⋃ (i : Fin t.card), (B' i).toSet := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iUnion, B']
    constructor
    · intro ⟨i, hi, hx⟩
      exact ⟨equiv ⟨i, hi⟩, by simp [hx]⟩
    · intro ⟨i, hx⟩
      exact ⟨(equiv.symm i).val, (equiv.symm i).property, hx⟩
  rw [h_eq]
  -- The finite union is elementary
  have hElem : IsElementary (⋃ (i : Fin t.card), (B' i).toSet) :=
    IsElementary.iUnion_boxes B'
  -- Almost-disjointness for Fin-indexed boxes
  have hB'_disj : Pairwise (Function.onFun AlmostDisjoint B') := by
    intro i j h_ne
    simp only [Function.onFun, B']
    apply hQ
    intro h_eq
    have heq : equiv.symm i = equiv.symm j := Subtype.ext h_eq
    exact h_ne (equiv.symm.injective heq)
  -- Apply IsElementary.almost_disjoint: measure = ∑ volumes
  have h_measure := IsElementary.almost_disjoint hElem B' rfl hB'_disj
  -- Convert measure to outer measure
  have h_outer := Lebesgue_outer_measure.elementary _ hElem
  -- Sum conversion: ∑ i : Fin t.card, (B' i).volume = ∑ i ∈ t, (Q i).volume
  have h_sum_eq : ∑ i : Fin t.card, (B' i).volume = ∑ i ∈ t, (Q i).volume := by
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_equiv equiv.symm ?_ ?_
    · intro i; simp [Finset.mem_univ, Finset.mem_attach]
    · intro i _; simp only [B']
  rw [h_outer, h_measure, h_sum_eq]
  -- Now need: ↑(∑ i ∈ t, (Q i).volume) = ∑ i ∈ t, ↑(Q i).volume
  exact EReal.coe_finset_sum (fun i _ => Box.volume_nonneg _)


/-- Helper: Bounded closed sets are measurable (Lemma 1.2.13(ii) for bounded case).
    For bounded closed E (compact by Heine-Borel), show that for any ε > 0,
    there exists open U ⊇ E with m\*(U \ E) ≤ ε. -/
private lemma IsClosed.measurable_of_bounded {d:ℕ} {E: Set (EuclideanSpace' d)}
    (hE: IsClosed E) (hE_bounded : Bornology.IsBounded E) : LebesgueMeasurable E := by
  intro ε hε
  -- Empty case
  by_cases hE_empty : E = ∅
  · use ∅
    refine ⟨isOpen_empty, ?_, ?_⟩
    · rw [hE_empty]
    · simp [Lebesgue_outer_measure.of_empty]; exact le_of_lt hε
  -- Non-empty bounded closed E is compact
  have hE_nonempty : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hE_empty
  -- Get open U with m*(U) ≤ m*(E) + ε/2
  have hε_half_pos : (0 : EReal) < ε / 2 := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top =>
      show (0 : EReal) < ⊤ / 2
      -- ⊤ / 2 = ⊤ in EReal since 2 > 0 and 2 ≠ ⊤
      have : (⊤ : EReal) / 2 = ⊤ := by
        have h2_pos : (0 : EReal) < 2 := by norm_num
        have h2_ne_top : (2 : EReal) ≠ ⊤ := by
          intro h
          have : (2 : EReal) = (2 : ℝ) := rfl
          rw [this] at h
          exact EReal.coe_ne_top 2 h
        exact EReal.top_div_of_pos_ne_top h2_pos h2_ne_top
      rw [this]
      exact EReal.zero_lt_top
    | coe r =>
      have hr_pos : 0 < r := EReal.coe_pos.mp hε
      rw [show (2 : EReal) = (2 : ℝ) from rfl, ← EReal.coe_div r 2]
      exact EReal.coe_pos.mpr (half_pos hr_pos)
  obtain ⟨U, hU_open, hE_sub_U, hU_meas⟩ := Lebesgue_outer_measure.exists_open_superset_measure_le E (ε/2) hε_half_pos
  use U
  refine ⟨hU_open, hE_sub_U, ?_⟩
  -- Key: show m*(U \ E) ≤ ε
  -- U \ E is open
  have h_diff_open : IsOpen (U \ E) := hU_open.sdiff hE
  -- Handle d = 0 separately
  by_cases hd : d = 0
  · -- In dimension 0, EuclideanSpace' 0 = Fin 0 → ℝ is a subsingleton
    -- Since E is nonempty and E ⊆ U, and U is nonempty (contains E), we have E = U
    -- Therefore U \ E = ∅, so m*(U \ E) = 0 ≤ ε
    subst hd
    have : Subsingleton (EuclideanSpace' 0) := by
      unfold EuclideanSpace'
      infer_instance
    have hU_nonempty : U.Nonempty := hE_nonempty.mono hE_sub_U
    have hEU_eq : E = U := by
      apply Set.Subset.antisymm hE_sub_U
      intro x hx
      obtain ⟨y, hy⟩ := hE_nonempty
      have hxy : x = y := Subsingleton.elim x y
      rw [hxy]
      exact hy
    rw [hEU_eq, Set.sdiff_self, Lebesgue_outer_measure.of_empty]
    exact le_of_lt hε
  push Not at hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  -- If U \ E is empty, trivial
  by_cases h_diff_empty : U \ E = ∅
  · rw [h_diff_empty, Lebesgue_outer_measure.of_empty]; exact le_of_lt hε
  -- Main argument: U \ E is nonempty open, decompose into cubes
  have h_diff_nonempty : (U \ E).Nonempty := Set.nonempty_iff_ne_empty.mpr h_diff_empty
  obtain ⟨Q, hQ_union, hQ_dyadic, hQ_pairwise⟩ := h_diff_open.eq_union_boxes hd_pos (U \ E) h_diff_nonempty
  rw [hQ_union]
  -- m*(⋃ Q_n) = ∑ |Q_n|
  have h_measure_eq : Lebesgue_outer_measure (⋃ n, (Q n).toSet) = ∑' n, (Q n).volume.toEReal := by
    have h1 := Lebesgue_outer_measure.union_of_almost_disjoint hQ_pairwise
    simp_rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _),
             IsElementary.measure_of_box] at h1
    exact h1
  rw [h_measure_eq]
  -- Use compactness: E is compact (closed + bounded)
  -- EuclideanSpace ℝ (Fin d) is finite-dimensional, hence ProperSpace
  -- By Heine-Borel: closed + bounded = compact in proper spaces
  have hE_compact : IsCompact E := Metric.isCompact_of_isClosed_isBounded hE hE_bounded
  calc ∑' n, (Q n).volume.toEReal
      = Lebesgue_outer_measure (⋃ n, (Q n).toSet) := h_measure_eq.symm
    _ = Lebesgue_outer_measure (U \ E) := by rw [← hQ_union]
    _ ≤ ε / 2 := by
        -- Key: E is compact, so m*(E) is finite (not ⊥ or ⊤)
        have hE_finite : Lebesgue_outer_measure E ≠ ⊤ :=
          Lebesgue_outer_measure.finite_of_compact hE_compact
        have hE_ne_bot : Lebesgue_outer_measure E ≠ ⊥ := by
          have h_nonneg : 0 ≤ Lebesgue_outer_measure E := Lebesgue_outer_measure.nonneg E
          intro h_eq
          rw [h_eq] at h_nonneg
          -- 0 ≤ ⊥ is false in EReal
          exact not_le.mpr EReal.bot_lt_zero h_nonneg

        -- For each finite N, show ∑_{i < N} vol(Q_i) ≤ ε/2
        have h_finite_sum_bound : ∀ (t : Finset ℕ),
            ∑ i ∈ t, ((Q i).volume : EReal) ≤ ε / 2 := by
          intro t
          -- Handle empty finset case
          by_cases ht_empty : t = ∅
          · rw [ht_empty]
            simp
            exact le_of_lt hε_half_pos
          -- Now t is nonempty
          -- Let F_t = ⋃_{i ∈ t} Q_i
          let F_t := ⋃ i ∈ t, (Q i).toSet
          -- F_t is compact (finite union of compact boxes)
          have hF_compact : IsCompact F_t := by
            -- Each box is compact (product of compact intervals)
            have hQ_compact : ∀ i ∈ t, IsCompact ((Q i).toSet) := by
              intro i _
              exact Box.isCompact (Q i) (Box.IsDyadic.all_sides_Icc (hQ_dyadic i))
            -- Finite union of compact sets is compact
            exact Finset.isCompact_biUnion t hQ_compact
          -- E ∩ F_t = ∅ (since F_t ⊆ U\E)
          have hE_F_disj : E ∩ F_t = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, F_t]
            intro hxE
            simp only [Set.mem_iUnion, not_exists]
            intro i hi
            -- x ∈ E and x ∈ Q_i, but Q_i ⊆ U\E
            have hQ_sub : (Q i).toSet ⊆ U \ E := by
              have : (Q i).toSet ⊆ ⋃ n, (Q n).toSet := by
                intro y hy
                exact Set.mem_iUnion_of_mem i hy
              rw [← hQ_union] at this
              exact this
            intro hxi
            exact (hQ_sub hxi).2 hxE
          -- By compactness: set_dist E F_t > 0 (t is nonempty, so F_t is nonempty)
          have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht_empty
          obtain ⟨i, hi⟩ := ht_ne
          have hF_nonempty : F_t.Nonempty :=
            (Box.toSet_nonempty_of_IsDyadic (hQ_dyadic i)).mono (Set.subset_biUnion_of_mem hi)
          have h_sep : set_dist E F_t > 0 :=
            dist_of_disj_compact_pos E F_t hE_nonempty hF_nonempty hE_compact hF_compact hE_F_disj
          -- By separation: m*(E ∪ F_t) = m*(E) + m*(F_t)
          have h_add : Lebesgue_outer_measure (E ∪ F_t) =
                       Lebesgue_outer_measure E + Lebesgue_outer_measure F_t :=
            Lebesgue_outer_measure.union_of_separated hd_pos h_sep
          -- E ∪ F_t ⊆ U
          have h_sub : E ∪ F_t ⊆ U := by
            intro x hx
            cases hx with
            | inl hxE => exact hE_sub_U hxE
            | inr hxF =>
              -- F_t ⊆ ⋃ n, Q_n = U\E ⊆ U
              have : F_t ⊆ ⋃ n, (Q n).toSet := by
                intro y hy
                simp [F_t] at hy
                obtain ⟨i, hi, hyi⟩ := hy
                exact Set.mem_iUnion_of_mem i hyi
              have hF_sub : (⋃ n, (Q n).toSet) ⊆ U := by
                rw [← hQ_union]
                exact Set.sdiff_subset
              exact hF_sub (this hxF)
          -- So m*(E ∪ F_t) ≤ m*(U) ≤ m*(E) + ε/2
          have h_bound : Lebesgue_outer_measure (E ∪ F_t) ≤ Lebesgue_outer_measure E + ε / 2 := by
            calc Lebesgue_outer_measure (E ∪ F_t)
                ≤ Lebesgue_outer_measure U := Lebesgue_outer_measure.mono h_sub
              _ ≤ Lebesgue_outer_measure E + ε / 2 := hU_meas
          -- Therefore m*(E) + m*(F_t) ≤ m*(E) + ε/2, so m*(F_t) ≤ ε/2
          rw [h_add] at h_bound
          -- Cancellation: m*(E) + m*(F_t) ≤ m*(E) + ε/2 implies m*(F_t) ≤ ε/2
          have h_F_bound : Lebesgue_outer_measure F_t ≤ ε / 2 := by
            -- Use EReal.sub_le_of_le_add': if a ≤ b + c then a - b ≤ c
            have h1 : Lebesgue_outer_measure E + Lebesgue_outer_measure F_t - Lebesgue_outer_measure E ≤ ε / 2 :=
              EReal.sub_le_of_le_add' h_bound
            -- Since m*(E) is finite (not ⊥ or ⊤), we have (m*(E) + m*(F_t)) - m*(E) = m*(F_t)
            -- Case analysis on m*(E) being a real number
            have h_cancel : Lebesgue_outer_measure E + Lebesgue_outer_measure F_t - Lebesgue_outer_measure E = Lebesgue_outer_measure F_t := by
              cases h : Lebesgue_outer_measure E with
              | bot => exact absurd h hE_ne_bot
              | top => exact absurd h hE_finite
              | coe r =>
                -- m*(E) = r (a real number), so the goal is already r + m*(F_t) - r = m*(F_t)
                exact EReal.add_sub_cancel_left
            rw [h_cancel] at h1
            exact h1
          -- Finally: m*(F_t) = ∑_{i ∈ t} vol(Q_i) by almost disjoint union
          calc ∑ i ∈ t, ((Q i).volume : EReal)
              = Lebesgue_outer_measure F_t := by
                symm
                exact Lebesgue_outer_measure.sum_of_almost_disjoint_finset hd_pos hQ_dyadic hQ_pairwise
            _ ≤ ε / 2 := h_F_bound

        -- Now: ∑' n, vol(Q_n) ≤ ε/2 by supremum of finite sums
        have hvol_nonneg : ∀ n, 0 ≤ (Q n).volume := fun n => Box.volume_nonneg _
        have h_range_bound : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((Q i).volume : EReal) ≤ ε / 2 :=
          fun N => h_finite_sum_bound (Finset.range N)
        have h_tsum_bound : ∑' n, ((Q n).volume : EReal) ≤ ε / 2 :=
          EReal.tsum_le_of_sum_range_le hvol_nonneg h_range_bound
        -- Convert back using h_measure_eq
        calc Lebesgue_outer_measure (U \ E)
            = Lebesgue_outer_measure (⋃ n, (Q n).toSet) := by rw [hQ_union]
          _ = ∑' n, ((Q n).volume : EReal) := h_measure_eq
          _ ≤ ε / 2 := h_tsum_bound
    _ ≤ ε := by
        cases ε with
        | bot => exact absurd hε (not_lt.mpr bot_le)
        | top => exact le_top
        | coe r =>
          have hr_pos : 0 < r := EReal.coe_pos.mp hε
          rw [show (2 : EReal) = (2 : ℝ) from rfl, ← EReal.coe_div r 2]
          exact EReal.coe_le_coe_iff.mpr (half_le_self (le_of_lt hr_pos))

/-- Lemma 1.2.13(ii) (Every closed set is Lebesgue measurable). -/
theorem IsClosed.measurable {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsClosed E) : LebesgueMeasurable E := by
  -- Write E = ⋃_{n=0}^∞ (E ∩ closedBall 0 n)
  have h_union : E = ⋃ n : ℕ, E ∩ Metric.closedBall 0 n := (Metric.iUnion_inter_closedBall_nat E 0).symm
  rw [h_union]
  -- Each E ∩ closedBall 0 n is closed (intersection of closed sets) and bounded
  have h_closed : ∀ n : ℕ, IsClosed (E ∩ Metric.closedBall 0 n) :=
    fun n => hE.inter Metric.isClosed_closedBall
  have h_bounded : ∀ n : ℕ, Bornology.IsBounded (E ∩ Metric.closedBall 0 n) :=
    fun n => Metric.isBounded_closedBall.subset Set.inter_subset_right
  -- Apply IsClosed.measurable_of_bounded to each piece
  have h_meas : ∀ n : ℕ, LebesgueMeasurable (E ∩ Metric.closedBall 0 n) :=
    fun n => IsClosed.measurable_of_bounded (h_closed n) (h_bounded n)
  -- Inline countable union proof (Lemma 1.2.13(vi) is defined later in this file)
  intro ε hε
  -- Convert EReal ε to a real number ε' with 0 < ε' ≤ ε
  obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top => exact ⟨1, one_pos, le_top⟩
    | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hε
      exact ⟨r, hr, le_refl _⟩
  -- For each n, get U_n open with (E ∩ closedBall 0 n) ⊆ U_n and m*(U_n \ (E ∩ closedBall 0 n)) ≤ ε'/2^(n+1)
  have hδ_pos : ∀ n, (0:EReal) < ε' / 2^(n+1) := fun n => by
    apply EReal.div_pos (EReal.coe_pos.mpr hε'_pos)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_pos.mpr (by positivity)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_ne_top ((2:ℝ)^(n+1))
  choose U hU_open hE_sub hU_diff using fun n => h_meas n (ε' / 2^(n+1)) (hδ_pos n)
  -- The open set is ⋃ n, U n
  use ⋃ n, U n
  constructor
  · exact isOpen_iUnion hU_open
  constructor
  · apply Set.iUnion_mono; intro n; exact hE_sub n
  · -- m*((⋃ n, U n) \ (⋃ n, E ∩ closedBall 0 n)) ≤ ε
    have h_diff_subset : (⋃ (n : ℕ), U n) \ (⋃ (n : ℕ), E ∩ Metric.closedBall 0 ↑n) ⊆ ⋃ (n : ℕ), (U n \ (E ∩ Metric.closedBall 0 ↑n)) := by
      intro x ⟨hx_in_U, hx_not_in_E⟩
      simp only [Set.mem_iUnion] at hx_in_U hx_not_in_E ⊢
      obtain ⟨k, hxk⟩ := hx_in_U
      use k
      constructor
      · exact hxk
      · intro hx_Ek; exact hx_not_in_E ⟨k, hx_Ek⟩
    calc Lebesgue_outer_measure ((⋃ (n : ℕ), U n) \ (⋃ (n : ℕ), E ∩ Metric.closedBall 0 ↑n))
        ≤ Lebesgue_outer_measure (⋃ (n : ℕ), (U n \ (E ∩ Metric.closedBall 0 ↑n))) :=
          Lebesgue_outer_measure.mono h_diff_subset
      _ ≤ ∑' (n : ℕ), Lebesgue_outer_measure (U n \ (E ∩ Metric.closedBall 0 ↑n)) :=
          Lebesgue_outer_measure.union_le _
      _ ≤ ∑' (n : ℕ), ((ε' / 2^(n+1) : ℝ) : EReal) := by
          have h_nonneg : ∀ n, 0 ≤ ε' / 2^(n+1) := fun n => by positivity
          have h_summable : Summable (fun n => ε' / 2^(n+1)) :=
            (summable_geometric_two' ε').congr (fun n => by ring)
          have h_f_nonneg : ∀ n, 0 ≤ Lebesgue_outer_measure (U n \ (E ∩ Metric.closedBall 0 ↑n)) :=
            fun n => Lebesgue_outer_measure.nonneg _
          have h_le_coe : ∀ n, Lebesgue_outer_measure (U n \ (E ∩ Metric.closedBall 0 ↑n)) ≤ ((ε' / 2^(n+1) : ℝ) : EReal) := by
            intro n
            calc Lebesgue_outer_measure (U n \ (E ∩ Metric.closedBall 0 ↑n))
                ≤ (↑ε' : EReal) / 2^(n+1) := hU_diff n
              _ = ↑(ε' / 2^(n+1)) := by
                  rw [EReal.coe_div]
                  congr 1
                  exact Eq.symm (EReal.coe_pow 2 (n + 1))
          exact EReal.tsum_le_coe_tsum_of_forall_le h_f_nonneg h_nonneg h_summable h_le_coe
      _ = ε' := by
          have h_sum : ∑' n : ℕ, (ε' : ℝ) / 2^(n+1) = ε' := tsum_geometric_eps ε' hε'_pos
          have h_summable : Summable (fun n => ε' / 2^(n+1)) :=
            (summable_geometric_two' ε').congr (fun n => by ring)
          have h_nonneg : ∀ n, 0 ≤ ε' / 2^(n+1) := fun n => by positivity
          rw [← EReal.coe_tsum_of_nonneg h_nonneg h_summable, h_sum]
      _ ≤ ε := hε'_le

abbrev IsNull {d:ℕ} (E: Set (EuclideanSpace' d)) : Prop := Lebesgue_outer_measure E = 0

/-- Lemma 1.2.13(iii) (Every null set is Lebesgue measurable). -/
theorem IsNull.measurable {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsNull E) : LebesgueMeasurable E := by
  -- Strategy: For any ε > 0, since m*(E) = 0, get a box cover with total volume < ε,
  -- then inflate boxes to open sets. The union is open and contains E.
  intro ε hε
  -- Handle dimension 0 separately
  by_cases hd : d = 0
  · -- In dimension 0, EuclideanSpace' 0 is a single point.
    -- Since m*(E) = 0 and m*(univ) = 1 for nonempty sets in d=0, E must be empty.
    -- Use U = E = ∅, which is open, E ⊆ U, and U \ E = ∅ has measure 0.
    subst hd
    -- In d=0: m*(E) = if E.Nonempty then 1 else 0
    -- hE : IsNull E is an abbrev for Lebesgue_outer_measure E = 0
    have hE' : Lebesgue_outer_measure E = 0 := hE
    rw [Lebesgue_outer_measure_of_dim_zero] at hE'
    simp only [ite_eq_right_iff, one_ne_zero] at hE'
    -- hE' : E.Nonempty → False, i.e., E = ∅
    have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE'
    use ∅
    refine ⟨isOpen_empty, ?_, ?_⟩
    · rw [hE_empty]
    · simp only [Set.empty_sdiff]
      rw [Lebesgue_outer_measure.of_empty]
      exact le_of_lt hε
  -- Now d > 0
  push Not at hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  -- m*(E) = 0 implies m*(E) ≠ ⊤
  have h_finite : Lebesgue_outer_measure E ≠ ⊤ := by rw [hE]; exact EReal.zero_ne_top
  -- Convert EReal ε to a real number
  -- Since ε > 0, get a real ε' with 0 < ε' and ε' ≤ ε
  obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top => exact ⟨1, one_pos, le_top⟩
    | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hε
      exact ⟨r, hr, le_refl _⟩
  -- Get an ε'/2-close box cover
  have hε2_pos : 0 < ε' / 2 := by linarith
  obtain ⟨S, hS_cover, hS_vol⟩ := Lebesgue_outer_measure.exists_cover_close hd_pos E (ε' / 2) hε2_pos h_finite
  -- hS_vol : ∑' n, (S n).volume.toEReal ≤ m*(E) + ε'/2 = 0 + ε'/2 = ε'/2
  rw [hE] at hS_vol
  simp only [zero_add] at hS_vol
  -- Inflate each box to get an open set containing it
  -- Use δₙ = ε' / 2^(n+2) so that ∑ δₙ = ε'/2
  let δ : ℕ → ℝ := fun n => ε' / 2 / 2 ^ (n + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by simp only [δ]; positivity
  -- Get inflated boxes using Box.inflate
  have h_inflate := fun n => Box.inflate (S n) (δ n) (hδ_pos n)
  choose U' hU'_subset hU'_open hU'_vol using h_inflate
  -- Define U as union of interiors of inflated boxes
  let U := ⋃ n, interior (U' n).toSet
  use U
  constructor
  · -- U is open (union of open sets)
    exact isOpen_iUnion (fun n => isOpen_interior)
  constructor
  · -- E ⊆ U
    calc E ⊆ ⋃ n, (S n).toSet := hS_cover
         _ ⊆ ⋃ n, interior (U' n).toSet := Set.iUnion_mono (fun n => hU'_subset n)
  · -- m*(U \ E) ≤ ε
    -- Key bounds: m*(U \ E) ≤ m*(U) ≤ ∑ |U' n|ᵥ ≤ ∑ (|S n|ᵥ + δ n) ≤ ε'/2 + ε'/2 = ε' ≤ ε
    have h1 : Lebesgue_outer_measure (U \ E) ≤ Lebesgue_outer_measure U :=
      Lebesgue_outer_measure.mono Set.sdiff_subset
    have h2 : Lebesgue_outer_measure U ≤ ∑' n, Lebesgue_outer_measure (interior (U' n).toSet) := by
      have : U = ⋃ n, interior (U' n).toSet := rfl
      rw [this]
      exact Lebesgue_outer_measure.union_le _
    -- Each interior has measure ≤ box volume
    have h3 : ∀ n, Lebesgue_outer_measure (interior (U' n).toSet) ≤ (U' n).volume.toEReal := by
      intro n
      calc Lebesgue_outer_measure (interior (U' n).toSet)
          ≤ Lebesgue_outer_measure (U' n).toSet := Lebesgue_outer_measure.mono interior_subset
        _ = (IsElementary.box (U' n)).measure.toEReal := by
            rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _)]
        _ = (U' n).volume.toEReal := by rw [IsElementary.measure_of_box]
    -- Each inflated box volume ≤ original + δ
    have h4 : ∀ n, (U' n).volume.toEReal ≤ ((S n).volume + δ n).toEReal := by
      intro n
      exact EReal.coe_le_coe_iff.mpr (hU'_vol n)
    -- The sum splits: ∑ (|S n|ᵥ + δ n) = ∑ |S n|ᵥ + ∑ δ n ≤ ε'/2 + ε'/2 = ε' ≤ ε
    have hδ_sum : ∑' n, (δ n : ℝ) = ε' / 2 := by
      simp only [δ, div_div]
      have h := tsum_geometric_two' (ε' / 2)
      convert h using 1
      congr 1
      ext n
      ring_nf
    -- Combine the bounds to show m*(U \ E) ≤ ε' ≤ ε
    -- Strategy:
    -- m*(U\E) ≤ m*(U) ≤ ∑ m*(interior U'_n) ≤ ∑ vol(U'_n) ≤ ∑ (vol(S_n) + δ_n)
    --         ≤ ∑ vol(S_n) + ∑ δ_n ≤ ε'/2 + ε'/2 = ε' ≤ ε
    -- The key steps use h1, h2, h3, h4, hS_vol, hδ_sum, hε'_le
    have h_sum_le : ∑' n, Lebesgue_outer_measure (interior (U' n).toSet) ≤ ε' := by
      -- Each interior measure ≤ vol(U' n) ≤ vol(S n) + δ n
      -- Sum: ∑ vol(S n) ≤ ε'/2, ∑ δ n = ε'/2, so total ≤ ε'
      -- First show δ is summable (geometric series)
      have hδ_summable : Summable δ := by
        simp only [δ, div_div]
        exact (summable_geometric_two' (ε' / 2)).congr (fun n => by ring_nf)
      -- Show volumes are summable (from the bound hS_vol)
      have hvol_nonneg : ∀ n, 0 ≤ (S n).volume := fun n => Box.volume_nonneg _
      have hvol_sum : Summable (fun n => (S n).volume) := by
        -- Key: use that the partial sums in EReal are bounded
        have h_partial_bound : ∀ t : Finset ℕ, (∑ n ∈ t, (S n).volume : EReal) ≤ ε' / 2 := by
          intro t
          calc (∑ n ∈ t, (S n).volume : EReal)
              ≤ ∑' n, ((S n).volume : EReal) := EReal.finset_sum_le_tsum hvol_nonneg t
            _ ≤ ε' / 2 := hS_vol
        -- In ℝ: partial sums bounded implies summable for nonneg sequences
        have h_partial_real : ∀ t : Finset ℕ, ∑ n ∈ t, (S n).volume ≤ ε' / 2 := by
          intro t
          have h := h_partial_bound t
          have h_coe : (∑ n ∈ t, (S n).volume : EReal) = ↑(∑ n ∈ t, (S n).volume) :=
            (EReal.coe_finset_sum (fun n _ => hvol_nonneg n)).symm
          rw [h_coe] at h; exact EReal.coe_le_coe_iff.mp h
        exact summable_of_sum_le hvol_nonneg h_partial_real
      have hsum_combined : Summable (fun n => (S n).volume + δ n) := hvol_sum.add hδ_summable
      -- Use transitivity through ε' bound:
      -- ∑ m*(interior U'_n) ≤ ∑ vol(U'_n) ≤ ∑ (vol S_n + δ_n) = ∑ vol S_n + ∑ δ_n ≤ ε'/2 + ε'/2 = ε'
      have h_interior_bound : ∀ n, Lebesgue_outer_measure (interior (U' n).toSet) ≤ ((S n).volume + δ n : EReal) := by
        intro n
        calc Lebesgue_outer_measure (interior (U' n).toSet)
            ≤ (U' n).volume.toEReal := h3 n
          _ ≤ ((S n).volume + δ n).toEReal := h4 n
          _ = ((S n).volume + δ n : EReal) := rfl
      -- Sum bound: use EReal.tsum_le_coe_tsum_of_forall_le
      have hg_nonneg : ∀ n, 0 ≤ (S n).volume + δ n := fun n => by linarith [hvol_nonneg n, hδ_pos n]
      have h_tsum_bound : ∑' n, Lebesgue_outer_measure (interior (U' n).toSet) ≤ ∑' n, ((S n).volume + δ n : EReal) :=
        EReal.tsum_le_coe_tsum_of_forall_le (fun n => Lebesgue_outer_measure.nonneg _)
          hg_nonneg hsum_combined h_interior_bound
      -- Key equality: tsums in EReal with coercion can be rewritten
      have h_tsum_eq : ∑' n, (↑(S n).volume + ↑(δ n) : EReal) = ↑(∑' n, ((S n).volume + δ n)) := by
        have h1 : ∑' n, (↑(S n).volume + ↑(δ n) : EReal) = ∑' n, ↑((S n).volume + δ n) := by
          apply tsum_congr
          intro n; exact (EReal.coe_add _ _).symm
        have h2 : ∑' n, (↑((S n).volume + δ n) : EReal) = ↑(∑' n, ((S n).volume + δ n)) :=
          (EReal.coe_tsum_of_nonneg hg_nonneg hsum_combined).symm
        rw [h1, h2]
      calc ∑' n, Lebesgue_outer_measure (interior (U' n).toSet)
          ≤ ∑' n, (↑(S n).volume + ↑(δ n) : EReal) := h_tsum_bound
        _ = ↑(∑' n, ((S n).volume + δ n)) := h_tsum_eq
        _ = ↑(∑' n, (S n).volume + ∑' n, δ n) := by rw [hvol_sum.tsum_add hδ_summable]
        _ = ↑(∑' n, (S n).volume) + ↑(∑' n, δ n) := by rw [EReal.coe_add]
        _ ≤ ↑(ε' / 2) + ↑(ε' / 2) := by
            apply add_le_add
            · have := EReal.coe_tsum_of_nonneg hvol_nonneg hvol_sum
              rw [this]; exact hS_vol
            · rw [hδ_sum]
        _ = ε' := by rw [← EReal.coe_add]; norm_cast; ring
    calc Lebesgue_outer_measure (U \ E)
        ≤ Lebesgue_outer_measure U := h1
      _ ≤ ∑' n, Lebesgue_outer_measure (interior (U' n).toSet) := h2
      _ ≤ ε' := h_sum_le
      _ ≤ ε := hε'_le

/-- A subset of a null set is null. -/
lemma IsNull.subset {d:ℕ} {E F : Set (EuclideanSpace' d)} (hE : IsNull E) (hFE : F ⊆ E) : IsNull F := by
  have := Lebesgue_outer_measure.mono hFE
  rw [hE] at this
  exact le_antisymm this (Lebesgue_outer_measure.nonneg F)

/-- Lemma 1.2.13(iv) (Empty set is measurable). -/
theorem LebesgueMeasurable.empty {d:ℕ} : LebesgueMeasurable (∅: Set (EuclideanSpace' d)) :=
-- use (i) directly
  IsOpen.measurable isOpen_empty

theorem LebesgueMeasurable.empty' {d:ℕ} : LebesgueMeasurable (∅: Set (EuclideanSpace' d)) := by
-- use definition of Lebesgue measurability
  intro ε hε
  use ∅
  constructor
  · exact isOpen_empty
  constructor
  · exact Set.empty_subset ∅
  · have h_empty : ∅ \ ∅ = (∅ : Set (EuclideanSpace' d)) := Set.sdiff_self
    rw [h_empty]
    rw [Lebesgue_outer_measure.of_empty d]
    exact le_of_lt hε

/-- Lemma 1.2.13(vi) (Countable union of measurable sets is measurable). -/
theorem LebesgueMeasurable.countable_union {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)) : LebesgueMeasurable (⋃ n, E n) := by
  -- Use the ε/2^n trick: let ε > 0 be arbitrary
  intro ε hε
  -- Convert EReal ε to a real number ε' with 0 < ε' ≤ ε
  obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top => exact ⟨1, one_pos, le_top⟩
    | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hε
      exact ⟨r, hr, le_refl _⟩
  -- For each n, get U_n open with E_n ⊆ U_n and m*(U_n \ E_n) ≤ ε'/2^(n+1)
  have hδ_pos : ∀ n, (0:EReal) < ε' / 2^(n+1) := fun n => by
    apply EReal.div_pos (EReal.coe_pos.mpr hε'_pos)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_pos.mpr (by positivity)
    · exact EReal.coe_pow 2 (n+1) ▸ EReal.coe_ne_top ((2:ℝ)^(n+1))
  -- Apply measurability of each E_n with ε'/2^(n+1)
  choose U hU_open hE_sub hU_diff using fun n => hE n (ε' / 2^(n+1)) (hδ_pos n)
  -- The open set is ⋃ n, U n
  use ⋃ n, U n
  constructor
  · -- ⋃ n, U n is open (union of open sets)
    exact isOpen_iUnion hU_open
  constructor
  · -- ⋃ n, E n ⊆ ⋃ n, U n
    apply Set.iUnion_mono
    intro n; exact hE_sub n
  · -- m*((⋃ n, U n) \ (⋃ n, E n)) ≤ ε
    -- Key: (⋃ U_n) \ (⋃ E_n) ⊆ ⋃ (U_n \ E_n)
    have h_diff_subset : (⋃ n, U n) \ (⋃ n, E n) ⊆ ⋃ n, (U n \ E n) := by
      intro x ⟨hx_in_U, hx_not_in_E⟩
      simp only [Set.mem_iUnion] at hx_in_U hx_not_in_E ⊢
      obtain ⟨k, hxk⟩ := hx_in_U
      use k
      constructor
      · exact hxk
      · intro hx_Ek
        exact hx_not_in_E ⟨k, hx_Ek⟩
    calc Lebesgue_outer_measure ((⋃ n, U n) \ (⋃ n, E n))
        ≤ Lebesgue_outer_measure (⋃ n, (U n \ E n)) :=
          Lebesgue_outer_measure.mono h_diff_subset
      _ ≤ ∑' n, Lebesgue_outer_measure (U n \ E n) :=
          Lebesgue_outer_measure.union_le _
      _ ≤ ∑' n, ((ε' / 2^(n+1) : ℝ) : EReal) := by
          -- Use EReal.tsum_le_coe_tsum_of_forall_le
          have h_nonneg : ∀ n, 0 ≤ ε' / 2^(n+1) := fun n => by positivity
          have h_summable : Summable (fun n => ε' / 2^(n+1)) :=
            (summable_geometric_two' ε').congr (fun n => by ring)
          have h_f_nonneg : ∀ n, 0 ≤ Lebesgue_outer_measure (U n \ E n) :=
            fun n => Lebesgue_outer_measure.nonneg _
          have h_le_coe : ∀ n, Lebesgue_outer_measure (U n \ E n) ≤ ((ε' / 2^(n+1) : ℝ) : EReal) := by
            intro n
            calc Lebesgue_outer_measure (U n \ E n)
                ≤ (↑ε' : EReal) / 2^(n+1) := hU_diff n
              _ = ↑(ε' / 2^(n+1)) := by
                  rw [EReal.coe_div]
                  congr 1
                  exact Eq.symm (EReal.coe_pow 2 (n + 1))
          exact EReal.tsum_le_coe_tsum_of_forall_le h_f_nonneg h_nonneg h_summable h_le_coe
      _ = ε' := by
          -- ∑ n, ε'/2^(n+1) = ε' (geometric series)
          have h_sum : ∑' n : ℕ, (ε' : ℝ) / 2^(n+1) = ε' := tsum_geometric_eps ε' hε'_pos
          have h_summable : Summable (fun n => ε' / 2^(n+1)) :=
            (summable_geometric_two' ε').congr (fun n => by ring)
          have h_nonneg : ∀ n, 0 ≤ ε' / 2^(n+1) := fun n => by positivity
          rw [← EReal.coe_tsum_of_nonneg h_nonneg h_summable, h_sum]
      _ ≤ ε := hε'_le

/-- Lemma 1.2.13(v) (Complement of a measurable set is measurable). -/
theorem LebesgueMeasurable.complement {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) : LebesgueMeasurable (Eᶜ) := by
  -- Strategy: For each n, find open Uₙ ⊇ E with m*(Uₙ \ E) ≤ 1/(n+1).
  -- Let Fₙ = Uₙᶜ (closed). Then Eᶜ ⊇ Fₙ and m*(Eᶜ \ Fₙ) = m*(Uₙ \ E) ≤ 1/(n+1).
  -- Let F = ⋃ Fₙ. Then m*(Eᶜ \ F) = 0 and Eᶜ = F ∪ (Eᶜ \ F).
  -- F is measurable (countable union of closed sets), Eᶜ \ F is null (hence measurable).

  -- Step 1: For each n, get open Uₙ with E ⊆ Uₙ and m*(Uₙ \ E) ≤ 1/(n+1)
  have h_eps_pos : ∀ n : ℕ, (0 : EReal) < 1 / (n + 1 : ℕ) := fun n => by
    have h1 : (0 : EReal) < 1 := EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1)
    have h2 : (0 : EReal) < (n + 1 : ℕ) := by
      simp only [Nat.cast_add, Nat.cast_one]
      exact EReal.coe_pos.mpr (by linarith : (0 : ℝ) < n + 1)
    exact EReal.div_pos h1 h2 (EReal.coe_ne_top _)
  choose U hU_open hE_sub_U hU_diff using fun n => hE (1 / (n + 1 : ℕ)) (h_eps_pos n)

  -- Step 2: Define Fₙ = Uₙᶜ (closed sets)
  let F_n : ℕ → Set (EuclideanSpace' d) := fun n => (U n)ᶜ
  have hF_closed : ∀ n, IsClosed (F_n n) := fun n => (hU_open n).isClosed_compl

  -- Key set-theoretic fact: Eᶜ \ Fₙ = Uₙ \ E
  have h_diff_eq : ∀ n, Eᶜ \ F_n n = U n \ E := fun n => by
    simp only [F_n, Set.sdiff_compl]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    tauto

  -- Step 3: Define F = ⋃ Fₙ (F-sigma set)
  let F := ⋃ n, F_n n

  -- Step 4: Show m*(Eᶜ \ F) = 0
  have h_diff_F : ∀ n, Eᶜ \ F ⊆ U n \ E := fun n => by
    have h1 : Eᶜ \ F ⊆ Eᶜ \ F_n n := Set.sdiff_subset_sdiff_right (Set.subset_iUnion F_n n)
    rw [h_diff_eq n] at h1
    exact h1

  have h_measure_bound : ∀ n, Lebesgue_outer_measure (Eᶜ \ F) ≤ 1 / (n + 1 : ℕ) := fun n =>
    calc Lebesgue_outer_measure (Eᶜ \ F)
        ≤ Lebesgue_outer_measure (U n \ E) := Lebesgue_outer_measure.mono (h_diff_F n)
      _ ≤ 1 / (n + 1 : ℕ) := hU_diff n

  have h_null : IsNull (Eᶜ \ F) := by
    apply le_antisymm
    · -- Show m*(Eᶜ \ F) ≤ 0 by showing it's ≤ 1/(n+1) for all n
      by_contra h_ne
      push Not at h_ne
      have h_pos : 0 < Lebesgue_outer_measure (Eᶜ \ F) := h_ne
      -- Get a real ε with 0 < ε ≤ m*(Eᶜ \ F)
      obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) ≤ Lebesgue_outer_measure (Eᶜ \ F) := by
        cases hm : Lebesgue_outer_measure (Eᶜ \ F) with
        | bot => rw [hm] at h_pos; exact absurd h_pos (not_lt.mpr bot_le)
        | top => exact ⟨1, one_pos, le_top⟩
        | coe r =>
          rw [hm] at h_pos
          have hr : 0 < r := EReal.coe_pos.mp h_pos
          exact ⟨r, hr, le_refl _⟩
      -- Find N with 1/(N+1) < ε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN1 : 1 / ((N : ℝ) + 1) < ε := by
        have h1 : 1 / ε < (N : ℝ) + 1 := lt_of_lt_of_le hN (by norm_cast; exact Nat.le_succ N)
        rw [one_div_lt hNp1_pos hε_pos]; exact h1
      -- h_measure_bound N says m*(Eᶜ \ F) ≤ 1/(N+1)
      have h_bound : Lebesgue_outer_measure (Eᶜ \ F) ≤ 1 / (N + 1 : ℕ) := h_measure_bound N
      have h_eq : (1 : EReal) / (N + 1 : ℕ) = ↑(1 / ((N : ℝ) + 1)) := by
        rw [EReal.coe_div, EReal.coe_one]; norm_cast
      rw [h_eq] at h_bound
      -- ε ≤ m*(Eᶜ \ F) ≤ 1/(N+1) < ε, contradiction
      have h_final : (ε : EReal) < (ε : EReal) := calc
        (ε : EReal) ≤ Lebesgue_outer_measure (Eᶜ \ F) := hε_le
        _ ≤ ↑(1 / ((N : ℝ) + 1)) := h_bound
        _ < ε := EReal.coe_lt_coe_iff.mpr hN1
      exact lt_irrefl (ε : EReal) h_final
    · exact Lebesgue_outer_measure.nonneg _

  -- Step 5: Show Eᶜ = F ∪ (Eᶜ \ F)
  have h_decomp : Eᶜ = F ∪ (Eᶜ \ F) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hxF : x ∈ F
      · left; exact hxF
      · right; exact ⟨hx, hxF⟩
    · intro h
      cases h with
      | inl hxF =>
        simp only [F, Set.mem_iUnion] at hxF
        obtain ⟨n, hxFn⟩ := hxF
        simp only [F_n, Set.mem_compl_iff] at hxFn
        have hxE : x ∉ E := fun h => hxFn (hE_sub_U n h)
        exact hxE
      | inr hxEcF => exact hxEcF.1

  -- Step 6: Apply measurability results
  rw [h_decomp]
  have hF_meas : LebesgueMeasurable F := by
    have : F = ⋃ n, F_n n := rfl
    rw [this]
    exact LebesgueMeasurable.countable_union (fun n => (hF_closed n).measurable)
  have hN_meas : LebesgueMeasurable (Eᶜ \ F) := h_null.measurable
  -- Union of two measurable sets
  let S : ℕ → Set (EuclideanSpace' d) := fun n => if n = 0 then F else if n = 1 then Eᶜ \ F else ∅
  have hS_meas : ∀ n, LebesgueMeasurable (S n) := fun n => by
    simp only [S]
    split_ifs with h0 h1
    · exact hF_meas
    · exact hN_meas
    · exact LebesgueMeasurable.empty
  have h_eq : F ∪ (Eᶜ \ F) = ⋃ n, S n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, S]
    constructor
    · intro h
      cases h with
      | inl hF => exact ⟨0, by simp [hF]⟩
      | inr hN => exact ⟨1, by simp [hN]⟩
    · intro ⟨n, hn⟩
      split_ifs at hn with h0 h1
      · left; exact hn
      · right; exact hn
      · exact absurd hn (Set.notMem_empty x)
  rw [h_eq]
  exact LebesgueMeasurable.countable_union hS_meas

theorem LebesgueMeasurable.finite_union {d n:ℕ} {E: Fin n → Set (EuclideanSpace' d)} (hE: ∀ i, LebesgueMeasurable (E i)) : LebesgueMeasurable (⋃ i, E i) := by
  -- Extend E to ℕ-indexed family by padding with empty sets
  let E' : ℕ → Set (EuclideanSpace' d) := fun k => if h : k < n then E ⟨k, h⟩ else ∅
  have hE'_meas : ∀ k, LebesgueMeasurable (E' k) := fun k => by
    simp only [E']
    split_ifs with hk
    · exact hE ⟨k, hk⟩
    · exact LebesgueMeasurable.empty
  -- Show ⋃ i : Fin n, E i = ⋃ k : ℕ, E' k
  have h_eq : (⋃ i : Fin n, E i) = ⋃ k : ℕ, E' k := by
    ext x
    simp only [Set.mem_iUnion, E']
    constructor
    · intro ⟨i, hx⟩
      use i.val
      simp only [i.isLt, ↓reduceDIte, hx]
    · intro ⟨k, hx⟩
      split_ifs at hx with hk
      · exact ⟨⟨k, hk⟩, hx⟩
      · exact absurd hx (Set.notMem_empty x)
  rw [h_eq]
  exact LebesgueMeasurable.countable_union hE'_meas

theorem LebesgueMeasurable.union {d :ℕ} {E F: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) : LebesgueMeasurable (E ∪ F) := by
  -- Express E ∪ F as union over Fin 2
  let S : Fin 2 → Set (EuclideanSpace' d) := ![E, F]
  have hS : ∀ i, LebesgueMeasurable (S i) := fun i => by fin_cases i <;> simp [S, hE, hF]
  have h_eq : E ∪ F = ⋃ i : Fin 2, S i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, S]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
  rw [h_eq]
  exact LebesgueMeasurable.finite_union hS

/-- Lemma 1.2.13(vii) (Countable intersection of measurable sets is measurable). -/
theorem LebesgueMeasurable.countable_inter {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)) : LebesgueMeasurable (⋂ n, E n) := by
  -- By de Morgan: ⋂ Eₙ = (⋃ Eₙᶜ)ᶜ
  have h_eq : (⋂ n, E n) = (⋃ n, (E n)ᶜ)ᶜ := by
    rw [Set.compl_iUnion]
    simp only [compl_compl]
  rw [h_eq]
  -- Each Eₙᶜ is measurable by (v)
  have hE_compl : ∀ n, LebesgueMeasurable ((E n)ᶜ) := fun n => (hE n).complement
  -- ⋃ Eₙᶜ is measurable by (vi)
  have h_union : LebesgueMeasurable (⋃ n, (E n)ᶜ) := LebesgueMeasurable.countable_union hE_compl
  -- (⋃ Eₙᶜ)ᶜ is measurable by (v) again
  exact h_union.complement

theorem LebesgueMeasurable.finite_inter {d n:ℕ} {E: Fin n → Set (EuclideanSpace' d)} (hE: ∀ i, LebesgueMeasurable (E i)) : LebesgueMeasurable (⋂ i, E i) := by
  -- Extend Fin n indexed family to ℕ indexed family with univ for k ≥ n
  let E' : ℕ → Set (EuclideanSpace' d) := fun k => if h : k < n then E ⟨k, h⟩ else Set.univ
  have hE'_meas : ∀ k, LebesgueMeasurable (E' k) := fun k => by
    simp only [E']
    split_ifs with hk
    · exact hE ⟨k, hk⟩
    · -- univ = ∅ᶜ, so measurable by complement of empty
      rw [← Set.compl_empty]
      exact LebesgueMeasurable.empty.complement
  have h_eq : (⋂ i : Fin n, E i) = ⋂ k : ℕ, E' k := by
    ext x
    simp only [Set.mem_iInter, E']
    constructor
    · intro hx k
      split_ifs with hk
      · exact hx ⟨k, hk⟩
      · exact Set.mem_univ x
    · intro hx ⟨i, hi⟩
      have := hx i
      simp only [hi, dite_true] at this
      exact this
  rw [h_eq]
  exact LebesgueMeasurable.countable_inter hE'_meas

theorem LebesgueMeasurable.inter {d :ℕ} {E F: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) : LebesgueMeasurable (E ∩ F) := by
  -- Express E ∩ F as intersection over Fin 2
  let S : Fin 2 → Set (EuclideanSpace' d) := ![E, F]
  have hS : ∀ i, LebesgueMeasurable (S i) := fun i => by fin_cases i <;> simp [S, hE, hF]
  have h_eq : E ∩ F = ⋂ i : Fin 2, S i := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, S]
    constructor
    · intro ⟨hxE, hxF⟩ i
      fin_cases i <;> simp_all
    · intro hx
      exact ⟨hx 0, hx 1⟩
  rw [h_eq]
  exact LebesgueMeasurable.finite_inter hS

/-- Finite intersection indexed by a {name}`Finset` is Lebesgue measurable. -/
lemma LebesgueMeasurable.finset_inter {d : ℕ} {α : Type*} [DecidableEq α]
    {E : α → Set (EuclideanSpace' d)} {S : Finset α}
    (hE : ∀ i ∈ S, LebesgueMeasurable (E i)) :
    LebesgueMeasurable (⋂ i ∈ S, E i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    rw [← Set.compl_empty]
    exact LebesgueMeasurable.empty.complement
  | insert a S' ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hE
    have hE_a := hE.1
    have hE_rest := fun i hi => hE.2 i hi
    rw [show (⋂ i ∈ insert a S', E i) = E a ∩ (⋂ i ∈ S', E i) by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨h a (Finset.mem_insert_self a S'), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩
      · intro ⟨ha', h⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ha'
        · exact h i hi']
    exact LebesgueMeasurable.inter hE_a (ih hE_rest)

/-- Finite union indexed by a {name}`Finset` is Lebesgue measurable. -/
lemma LebesgueMeasurable.finset_union {d : ℕ} {α : Type*} [DecidableEq α]
    {E : α → Set (EuclideanSpace' d)} {S : Finset α}
    (hE : ∀ i ∈ S, LebesgueMeasurable (E i)) :
    LebesgueMeasurable (⋃ i ∈ S, E i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact LebesgueMeasurable.empty
  | insert a S' ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hE
    have hE_a := hE.1
    have hE_rest := fun i hi => hE.2 i hi
    rw [show (⋃ i ∈ insert a S', E i) = E a ∪ (⋃ i ∈ S', E i) by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · intro ⟨i, hi, hx⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · left; exact hx
        · right; exact ⟨i, hi', hx⟩
      · intro h
        cases h with
        | inl h => exact ⟨a, Finset.mem_insert_self a S', h⟩
        | inr h => obtain ⟨i, hi, hx⟩ := h; exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩]
    exact LebesgueMeasurable.union hE_a (ih hE_rest)

/-- If A = B outside a null set N (i.e., A ∩ Nᶜ = B ∩ Nᶜ), then A is measurable if B is. -/
lemma LebesgueMeasurable.of_ae_eq {d : ℕ} {A B N : Set (EuclideanSpace' d)}
    (hB : LebesgueMeasurable B) (hN : IsNull N) (h_eq : A ∩ Nᶜ = B ∩ Nᶜ) :
    LebesgueMeasurable A := by
  -- A = (B ∩ Nᶜ) ∪ (A ∩ N)
  have h_decomp : A = (B ∩ Nᶜ) ∪ (A ∩ N) := by
    ext x
    constructor
    · intro hx
      by_cases hxN : x ∈ N
      · right; exact ⟨hx, hxN⟩
      · left; rw [← h_eq]; exact ⟨hx, hxN⟩
    · intro hx
      cases hx with
      | inl h => rw [← h_eq] at h; exact h.1
      | inr h => exact h.1
  rw [h_decomp]
  apply LebesgueMeasurable.union
  · exact LebesgueMeasurable.inter hB (IsNull.measurable hN).complement
  · exact IsNull.measurable (IsNull.subset hN Set.inter_subset_right)

/-- Closed balls are Lebesgue measurable. -/
lemma LebesgueMeasurable.closedBall {d : ℕ} (c : EuclideanSpace' d) (r : ℝ) :
    LebesgueMeasurable (Metric.closedBall c r) :=
  Metric.isClosed_closedBall.measurable

private lemma Lebesgue_outer_measure.union_le_add {d : ℕ} (A B : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure (A ∪ B) ≤ Lebesgue_outer_measure A + Lebesgue_outer_measure B := by
  let S : Fin 2 → Set (EuclideanSpace' d) := ![A, B]
  have h_eq : A ∪ B = ⋃ i : Fin 2, S i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, S]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · left; exact hi
      · right; exact hi
  rw [h_eq]
  calc Lebesgue_outer_measure (⋃ i : Fin 2, S i)
      ≤ ∑ i : Fin 2, Lebesgue_outer_measure (S i) := Lebesgue_outer_measure.finite_union_le S
    _ = Lebesgue_outer_measure A + Lebesgue_outer_measure B := by
        simp [Fin.sum_univ_two, S]

private lemma Box.measurable {d : ℕ} (B : Box d) : LebesgueMeasurable B.toSet := by
  have h_eq : B.toSet = ⋂ i : Fin d, { x : EuclideanSpace' d | x i ∈ (B.side i).toSet } := by
    ext x
    simp [Box.mem_toSet]
  rw [h_eq]
  apply LebesgueMeasurable.finite_inter
  intro i
  have hcont : Continuous (fun x : EuclideanSpace' d => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  cases hI : B.side i with
  | Ioo a b =>
    exact (isOpen_Ioo.preimage hcont).measurable
  | Icc a b =>
    exact (isClosed_Icc.preimage hcont).measurable
  | Ioc a b =>
    have h_set : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Ioc a b).toSet } =
        { x : EuclideanSpace' d | x i ∈ Set.Ioi a } ∩ { x : EuclideanSpace' d | x i ∈ Set.Iic b } := by
      ext x
      simp [BoundedInterval.set_Ioc, Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic]
    rw [h_set]
    exact LebesgueMeasurable.inter
      (isOpen_Ioi.preimage hcont).measurable
      (isClosed_Iic.preimage hcont).measurable
  | Ico a b =>
    have h_set : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Ico a b).toSet } =
        { x : EuclideanSpace' d | x i ∈ Set.Ici a } ∩ { x : EuclideanSpace' d | x i ∈ Set.Iio b } := by
      ext x
      simp [BoundedInterval.set_Ico, Set.mem_Ico, Set.mem_Ici, Set.mem_Iio]
    rw [h_set]
    exact LebesgueMeasurable.inter
      (isClosed_Ici.preimage hcont).measurable
      (isOpen_Iio.preimage hcont).measurable

lemma IsElementary.measurable {d : ℕ} {E : Set (EuclideanSpace' d)} (hE : IsElementary E) :
    LebesgueMeasurable E := by
  obtain ⟨S, rfl⟩ := hE
  exact LebesgueMeasurable.finset_union (fun B _ => Box.measurable B)

/-- Exercise 1.2.7 (Criteria for measurability). -/
theorem LebesgueMeasurable.TFAE {d:ℕ} (E: Set (EuclideanSpace' d)) :
    [
      LebesgueMeasurable E,
      (∀ ε > 0, ∃ U : Set (EuclideanSpace' d), IsOpen U ∧ E ⊆ U ∧ Lebesgue_outer_measure (U \ E) ≤ ε),
      (∀ ε > 0, ∃ U : Set (EuclideanSpace' d), IsOpen U ∧ Lebesgue_outer_measure (symmDiff U E) ≤ ε),
      (∀ ε > 0, ∃ F: Set (EuclideanSpace' d), IsClosed F ∧ F ⊆ E ∧ Lebesgue_outer_measure (E \ F) ≤ ε),
      (∀ ε > 0, ∃ F: Set (EuclideanSpace' d), IsClosed F ∧ Lebesgue_outer_measure (symmDiff F E) ≤ ε),
      (∀ ε > 0, ∃ E': Set (EuclideanSpace' d), LebesgueMeasurable E' ∧ Lebesgue_outer_measure (symmDiff E' E) ≤ ε)
    ].TFAE
  := by
  -- [Exercise solution]
  tfae_have 1 → 2 := fun h => h
  tfae_have 2 → 1 := fun h => h
  tfae_have 2 → 3 := by
    intro h ε hε
    obtain ⟨U, hU_open, hEU, hU_meas⟩ := h ε hε
    refine ⟨U, hU_open, ?_⟩
    have h_symm : symmDiff U E = U \ E := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      tauto
    rw [h_symm]
    exact hU_meas
  tfae_have 3 → 6 := by
    intro h ε hε
    obtain ⟨U, hU_open, hU_meas⟩ := h ε hε
    exact ⟨U, hU_open.measurable, hU_meas⟩
  tfae_have 2 → 4 := by
    intro h ε hε
    have hEc : LebesgueMeasurable Eᶜ := LebesgueMeasurable.complement h
    obtain ⟨U, hU_open, hEcU, hU_meas⟩ := hEc ε hε
    refine ⟨Uᶜ, hU_open.isClosed_compl, ?_, ?_⟩
    · intro x hx
      by_contra hxE
      exact hx (hEcU hxE)
    · have h_eq : E \ Uᶜ = U \ Eᶜ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_compl_iff]
        tauto
      rw [h_eq]
      exact hU_meas
  tfae_have 4 → 5 := by
    intro h ε hε
    obtain ⟨F, hF_closed, hFE, hF_meas⟩ := h ε hε
    refine ⟨F, hF_closed, ?_⟩
    have h_symm : symmDiff F E = E \ F := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      tauto
    rw [h_symm]
    exact hF_meas
  tfae_have 5 → 6 := by
    intro h ε hε
    obtain ⟨F, hF_closed, hF_meas⟩ := h ε hε
    exact ⟨F, hF_closed.measurable, hF_meas⟩
  tfae_have 6 → 2 := by
    intro h ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    have h3_pos : (0 : EReal) < (ε' / 3 : ℝ) := EReal.coe_pos.mpr (by positivity)
    obtain ⟨E', hE'_meas, hE'_symm⟩ := h (ε' / 3 : ℝ) h3_pos
    obtain ⟨U₁, hU₁_open, hE'U₁, hU₁_diff⟩ := hE'_meas (ε' / 3 : ℝ) h3_pos
    obtain ⟨U₂, hU₂_open, hsymmU₂, hU₂_meas⟩ :=
      Lebesgue_outer_measure.exists_open_superset_measure_le (symmDiff E' E) (ε' / 3 : ℝ) h3_pos
    refine ⟨U₁ ∪ U₂, hU₁_open.union hU₂_open, ?_, ?_⟩
    · intro x hx
      by_cases hxE' : x ∈ E'
      · exact Or.inl (hE'U₁ hxE')
      · exact Or.inr (hsymmU₂ (Set.mem_symmDiff.mpr (Or.inr ⟨hx, hxE'⟩)))
    · have h_sub : (U₁ ∪ U₂) \ E ⊆ (U₁ \ E') ∪ U₂ := by
        intro x ⟨hxU, hxE⟩
        rcases hxU with hxU₁ | hxU₂
        · by_cases hxU₂ : x ∈ U₂
          · exact Or.inr hxU₂
          · left
            refine ⟨hxU₁, fun hxE' => ?_⟩
            exact hxU₂ (hsymmU₂ (Set.mem_symmDiff.mpr (Or.inl ⟨hxE', hxE⟩)))
        · exact Or.inr hxU₂
      calc Lebesgue_outer_measure ((U₁ ∪ U₂) \ E)
          ≤ Lebesgue_outer_measure ((U₁ \ E') ∪ U₂) := Lebesgue_outer_measure.mono h_sub
        _ ≤ Lebesgue_outer_measure (U₁ \ E') + Lebesgue_outer_measure U₂ :=
            Lebesgue_outer_measure.union_le_add _ _
        _ ≤ ((ε' / 3 : ℝ) : EReal) + (Lebesgue_outer_measure (symmDiff E' E) + ((ε' / 3 : ℝ) : EReal)) :=
            add_le_add hU₁_diff hU₂_meas
        _ ≤ ((ε' / 3 : ℝ) : EReal) + (((ε' / 3 : ℝ) : EReal) + ((ε' / 3 : ℝ) : EReal)) := by
            gcongr
        _ = (ε' : EReal) := by
            rw [← EReal.coe_add, ← EReal.coe_add]
            congr 1
            ring
        _ ≤ ε := hε'_le
  tfae_finish

/-- Exercise 1.2.8 -/
theorem Jordan_measurable.lebesgue {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) : LebesgueMeasurable E := by
  -- [Exercise solution]
  have h_tfae_J := (JordanMeasurable.equiv hE.1).out 1 3
  have h_tfae_L := (LebesgueMeasurable.TFAE E).out 1 6
  apply h_tfae_L.mpr
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top => exact ⟨1, one_pos, le_top⟩
    | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
  obtain ⟨A, hA, h_symm⟩ := h_tfae_J.mp hE ε' hε'_pos
  refine ⟨A, IsElementary.measurable hA, ?_⟩
  have h_bdd : Bornology.IsBounded (symmDiff A E) := by
    rw [symmDiff_comm]
    exact (hE.1.union (IsElementary.isBounded hA)).subset (fun x hx => by
      rcases Set.mem_symmDiff.mp hx with hx | hx
      · exact Or.inl hx.1
      · exact Or.inr hx.1)
  calc Lebesgue_outer_measure (symmDiff A E)
      ≤ Jordan_outer_measure (symmDiff A E) := Lebesgue_outer_measure_le_Jordan h_bdd
    _ = Jordan_outer_measure (symmDiff E A) := by rw [symmDiff_comm]
    _ ≤ (ε' : EReal) := EReal.coe_le_coe_iff.mpr h_symm
    _ ≤ ε := hε'_le

open BoundedInterval

noncomputable section
abbrev CantorInterval (n:ℕ) : Set ℝ := ⋃ a : Fin n → ({0, 2}:Set ℕ), (Icc (∑ i, (a i)/(3:ℝ)^(i.val+1)) (∑ i, a i/(3:ℝ)^(i.val+1) + 1/(3:ℝ)^n)).toSet

abbrev CantorSet : Set ℝ := ⋂ n : ℕ, CantorInterval n
end

/-- Exercise 1.2.9 (Middle thirds Cantor set ) -/
theorem CantorSet.compact : IsCompact CantorSet := by
  -- [Exercise solution]
  have h_closed : IsClosed CantorSet := by
    apply isClosed_iInter
    intro n
    have : Finite ({0, 2} : Set ℕ) := (Set.finite_singleton 2).insert 0
    apply isClosed_iUnion_of_finite
    intro a
    rw [BoundedInterval.set_Icc]
    exact isClosed_Icc
  have h_bdd : Bornology.IsBounded CantorSet := by
    apply (Metric.isBounded_Icc (a := (0 : ℝ)) (b := 1)).subset
    intro x hx
    have hx0 : x ∈ CantorInterval 0 := Set.mem_iInter.mp hx 0
    simp only [CantorInterval, Set.mem_iUnion, BoundedInterval.set_Icc, Set.mem_Icc] at hx0
    obtain ⟨a, ha⟩ := hx0
    simpa using ha
  exact Metric.isCompact_of_isClosed_isBounded h_closed h_bdd

theorem CantorSet.uncountable : Uncountable CantorSet := by
  -- [Exercise solution]
  let digit : (ℕ → Bool) → ℕ → ℝ := fun b k => if b k then 2 else 0
  let φ : (ℕ → Bool) → ℝ := fun b => ∑' k : ℕ, digit b k / (3 : ℝ) ^ (k + 1)
  have h_summable : ∀ b : ℕ → Bool, Summable (fun k : ℕ => digit b k / (3 : ℝ) ^ (k + 1)) := by
    intro b
    have h_geom : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) = fun k => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
        ext k
        rw [div_pow, one_pow]
        field_simp
        ring
      rw [h_eq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    apply Summable.of_nonneg_of_le (fun k => by dsimp [digit]; split_ifs <;> positivity) _ h_geom
    intro k
    dsimp [digit]
    split_ifs <;> gcongr; norm_num
  have h_mem : ∀ b : ℕ → Bool, φ b ∈ CantorSet := by
    intro b
    rw [Set.mem_iInter]
    intro n
    rw [Set.mem_iUnion]
    let a : Fin n → ({0, 2} : Set ℕ) := fun i =>
      ⟨if b i.val then 2 else 0, by split_ifs <;> simp⟩
    refine ⟨a, ?_⟩
    rw [BoundedInterval.set_Icc, Set.mem_Icc]
    have h_split : φ b = (∑ i ∈ Finset.range n, digit b i / (3 : ℝ) ^ (i + 1)) +
        ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) :=
      (Summable.sum_add_tsum_nat_add n (h_summable b)).symm
    have h_prefix : ∑ i : Fin n, ((a i : ℕ) : ℝ) / (3 : ℝ) ^ (i.val + 1) =
        ∑ i ∈ Finset.range n, digit b i / (3 : ℝ) ^ (i + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => digit b i / (3 : ℝ) ^ (i + 1))]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a, digit]
      split_ifs <;> simp
    have h_tail_summable : Summable (fun k : ℕ => digit b (k + n) / (3 : ℝ) ^ (k + n + 1)) :=
      (summable_nat_add_iff n).mpr (h_summable b)
    have h_tail_nonneg : 0 ≤ ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) := by
      apply tsum_nonneg
      intro k
      dsimp [digit]
      split_ifs <;> positivity
    have h_tail_geom : ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + n + 1) = 1 / (3 : ℝ) ^ n := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) =
          fun k => (2 / (3 : ℝ) ^ (n + 1)) * (1 / 3 : ℝ) ^ k := by
        ext k
        rw [show k + n + 1 = (n + 1) + k by omega, pow_add, div_pow, one_pow]
        field_simp
      rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      rw [pow_succ]
      have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
    have h_geom_summable : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) =
          fun k => (2 / (3 : ℝ) ^ (n + 1)) * (1 / 3 : ℝ) ^ k := by
        ext k
        rw [show k + n + 1 = (n + 1) + k by omega, pow_add, div_pow, one_pow]
        field_simp
      rw [h_eq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h_tail_le : ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) ≤ 1 / (3 : ℝ) ^ n := by
      calc ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1)
          ≤ ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + n + 1) := by
            apply h_tail_summable.tsum_le_tsum _ h_geom_summable
            intro k
            dsimp [digit]
            split_ifs <;> gcongr; norm_num
        _ = 1 / (3 : ℝ) ^ n := h_tail_geom
    rw [h_split, h_prefix]
    constructor <;> linarith
  have h_inj : Function.Injective (fun b : ℕ → Bool => (⟨φ b, h_mem b⟩ : CantorSet)) := by
    intro b₁ b₂ heq
    have h_val : φ b₁ = φ b₂ := congrArg Subtype.val heq
    by_contra hne
    have h_ex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let n := Nat.find h_ex
    have hn : b₁ n ≠ b₂ n := Nat.find_spec h_ex
    have h_lt : ∀ k < n, b₁ k = b₂ k := fun k hk => not_not.mp (Nat.find_min h_ex hk)
    have h_diff_lt : ∀ b₁ b₂ : ℕ → Bool, (∀ k < n, b₁ k = b₂ k) →
        b₁ n = false → b₂ n = true → φ b₁ < φ b₂ := by
      intro x y hxy hx hy
      have h_split_x : φ x = (∑ i ∈ Finset.range (n + 1), digit x i / (3 : ℝ) ^ (i + 1)) +
          ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        (Summable.sum_add_tsum_nat_add (n + 1) (h_summable x)).symm
      have h_split_y : φ y = (∑ i ∈ Finset.range (n + 1), digit y i / (3 : ℝ) ^ (i + 1)) +
          ∑' k : ℕ, digit y (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        (Summable.sum_add_tsum_nat_add (n + 1) (h_summable y)).symm
      have h_prefix_diff :
          ∑ i ∈ Finset.range (n + 1), digit y i / (3 : ℝ) ^ (i + 1) -
            ∑ i ∈ Finset.range (n + 1), digit x i / (3 : ℝ) ^ (i + 1) =
            2 / (3 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h_eq_sum : ∑ i ∈ Finset.range n, digit y i / (3 : ℝ) ^ (i + 1) =
            ∑ i ∈ Finset.range n, digit x i / (3 : ℝ) ^ (i + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          simp [digit, hxy i hi]
        rw [h_eq_sum]
        simp [digit, hx, hy]
      have h_tail_x_le : ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) ≤
          1 / (3 : ℝ) ^ (n + 1) := by
        have h_geom_sum : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) := by
          have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) =
              fun k => (2 / (3 : ℝ) ^ (n + 2)) * (1 / 3 : ℝ) ^ k := by
            ext k
            rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add, div_pow, one_pow]
            field_simp
          rw [h_eq]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have h_geom_val : ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1) = 1 / (3 : ℝ) ^ (n + 1) := by
          have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) =
              fun k => (2 / (3 : ℝ) ^ (n + 2)) * (1 / 3 : ℝ) ^ k := by
            ext k
            rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add, div_pow, one_pow]
            field_simp
          rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
          field_simp
          ring
        calc ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1)
            ≤ ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1) := by
              apply ((summable_nat_add_iff (n + 1)).mpr (h_summable x)).tsum_le_tsum _ h_geom_sum
              intro k
              dsimp [digit]
              split_ifs <;> gcongr; norm_num
          _ = 1 / (3 : ℝ) ^ (n + 1) := h_geom_val
      have h_tail_y_nonneg : 0 ≤ ∑' k : ℕ, digit y (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        tsum_nonneg (fun k => by dsimp [digit]; split_ifs <;> positivity)
      have h_pos : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1) := by positivity
      have h_two_sub : (2 : ℝ) / (3 : ℝ) ^ (n + 1) - 1 / (3 : ℝ) ^ (n + 1) = 1 / (3 : ℝ) ^ (n + 1) := by ring
      linarith
    cases hx : b₁ n <;> cases hy : b₂ n
    · exact absurd (hx.trans hy.symm) hn
    · exact ne_of_lt (h_diff_lt b₁ b₂ h_lt hx hy) h_val
    · exact ne_of_gt (h_diff_lt b₂ b₁ (fun k hk => (h_lt k hk).symm) hy hx) h_val
    · exact absurd (hx.trans hy.symm) hn
  rw [uncountable_iff_not_countable]
  intro h_cnt
  have : Countable (ℕ → Bool) := h_inj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let f : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg f
  have hfn := congr_fun hn n
  dsimp [f] at hfn
  cases hgn : g n n <;> simp [hgn] at hfn

theorem CantorSet.null : IsNull (Real.equiv_EuclideanSpace' '' CantorSet) := by
  -- [Exercise solution]
  apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
  have h_bound : ∀ n : ℕ,
      Lebesgue_outer_measure (Real.equiv_EuclideanSpace' '' CantorSet) ≤ (((2 / 3 : ℝ) ^ n : ℝ) : EReal) := by
    intro n
    let box_of : (Fin n → Bool) → Box 1 := fun b =>
      (Icc (∑ i : Fin n, (if b i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1))
           (∑ i : Fin n, (if b i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1) + 1 / (3 : ℝ) ^ n) : Box 1)
    have h_cover : Real.equiv_EuclideanSpace' '' CantorSet ⊆ ⋃ b : Fin n → Bool, (box_of b).toSet := by
      rintro y ⟨x, hx, rfl⟩
      have hxn : x ∈ CantorInterval n := Set.mem_iInter.mp hx n
      simp only [CantorInterval, Set.mem_iUnion] at hxn
      obtain ⟨a, ha⟩ := hxn
      let b : Fin n → Bool := fun i => decide ((a i).val = 2)
      refine Set.mem_iUnion.mpr ⟨b, ?_⟩
      have h_sum_eq : ∑ i : Fin n, (if b i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1) =
          ∑ i : Fin n, ((a i : ℕ) : ℝ) / (3 : ℝ) ^ (i.val + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        have ha_mem : (a i).val = 0 ∨ (a i).val = 2 := by
          have hp := (a i).property
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          exact hp
        rcases ha_mem with h0 | h2
        · simp [b, h0]
        · simp [b, h2]
      rw [BoundedInterval.coe_of_box]
      simp only [BoundedInterval.set_Icc]
      rw [h_sum_eq]
      exact ⟨x, ha, rfl⟩
    let e := (Fintype.equivFin (Fin n → Bool)).symm
    let B : Fin (Fintype.card (Fin n → Bool)) → Box 1 := fun i => box_of (e i)
    have h_union_eq : (⋃ b : Fin n → Bool, (box_of b).toSet) = ⋃ i, (B i).toSet := by
      ext y
      simp only [Set.mem_iUnion, B]
      constructor
      · intro ⟨b, hb⟩
        exact ⟨e.symm b, by simpa using hb⟩
      · intro ⟨i, hi⟩
        exact ⟨e i, hi⟩
    have h_vol : ∀ b : Fin n → Bool, |(box_of b)|ᵥ = 1 / (3 : ℝ) ^ n := by
      intro b
      simp only [box_of, Box.volume_of_interval, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
      have h_pos : 0 ≤ 1 / (3 : ℝ) ^ n := by positivity
      linarith [max_eq_left (show 0 ≤ (∑ i : Fin n, (if b i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1) + 1 / (3 : ℝ) ^ n) -
          ∑ i : Fin n, (if b i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1) by linarith)]
    calc Lebesgue_outer_measure (Real.equiv_EuclideanSpace' '' CantorSet)
        ≤ Lebesgue_outer_measure (⋃ b : Fin n → Bool, (box_of b).toSet) :=
          Lebesgue_outer_measure.mono h_cover
      _ = Lebesgue_outer_measure (⋃ i, (B i).toSet) := by rw [h_union_eq]
      _ ≤ ∑ i : Fin (Fintype.card (Fin n → Bool)), Lebesgue_outer_measure (B i).toSet :=
          Lebesgue_outer_measure.finite_union_le (fun i => (B i).toSet)
      _ = ∑ i : Fin (Fintype.card (Fin n → Bool)), ((1 / (3 : ℝ) ^ n : ℝ) : EReal) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box, h_vol]
      _ = (((Fintype.card (Fin n → Bool) : ℝ) * (1 / (3 : ℝ) ^ n) : ℝ) : EReal) := by
          rw [← EReal.coe_finset_sum (fun _ _ => by positivity)]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (((2 / 3 : ℝ) ^ n : ℝ) : EReal) := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          rw [div_pow]
          ring
  apply EReal.le_of_forall_pos_le_add'
  intro ε hε
  rw [zero_add]
  have h_tendsto : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (h_tendsto.eventually (gt_mem_nhds hε)).exists
  exact (h_bound n).trans (EReal.coe_le_coe_iff.mpr (le_of_lt hn))

-- Helper for Exercise 1.2.10 (challenge version): [0,1) is not a countable disjoint union of closed sets in ℝ.
private lemma not_countable_disjoint_closed_Ico :
    ¬ ∃ (E: ℕ → Set ℝ), (∀ n, IsClosed (E n)) ∧ (Set.univ.PairwiseDisjoint (fun n ↦ (E n)) ) ∧ (⋃ n, (E n) = Set.Ico 0 1) := by
  rintro ⟨E, hE_closed, hE_disj, hE_union⟩
  let K := Set.Icc (0 : ℝ) 1
  let F : ℕ → Set ℝ := fun n => match n with | 0 => {1} | k + 1 => E k
  have hF_closed : ∀ n, IsClosed (F n) := by
    intro n
    cases n with
    | zero => exact isClosed_singleton
    | succ k => exact hE_closed k
  have hF_sub : ∀ n, F n ⊆ K := by
    intro n x hx
    cases n with
    | zero =>
      simp only [F, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨zero_le_one, le_refl 1⟩
    | succ k =>
      have hx_union : x ∈ ⋃ m, E m := Set.mem_iUnion.mpr ⟨k, hx⟩
      rw [hE_union] at hx_union
      exact ⟨hx_union.1, le_of_lt hx_union.2⟩
  have hF_disj : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ k =>
        simp only [F, Set.mem_singleton_iff] at hxi
        have hxk : x ∈ Set.Ico (0 : ℝ) 1 := hE_union ▸ Set.mem_iUnion.mpr ⟨k, hxj⟩
        linarith [hxi, hxk.2]
    | succ k₁ =>
      cases j with
      | zero =>
        simp only [F, Set.mem_singleton_iff] at hxj
        have hxk : x ∈ Set.Ico (0 : ℝ) 1 := hE_union ▸ Set.mem_iUnion.mpr ⟨k₁, hxi⟩
        linarith [hxj, hxk.2]
      | succ k₂ =>
        have hk : k₁ ≠ k₂ := fun h => hij (congrArg Nat.succ h)
        exact Set.disjoint_iff.mp (hE_disj (Set.mem_univ k₁) (Set.mem_univ k₂) hk) ⟨hxi, hxj⟩
  have hF_union : (⋃ n, F n) = K := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact hF_sub n hn
    · intro hx
      by_cases hx1 : x = 1
      · exact Set.mem_iUnion.mpr ⟨0, by simp [F, hx1]⟩
      · have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
        rw [← hE_union] at hx_Ico
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx_Ico
        exact Set.mem_iUnion.mpr ⟨k + 1, hk⟩
  let A : ℕ → Set K := fun n => Subtype.val ⁻¹' (F n)
  have hA_closed : ∀ n, IsClosed (A n) := fun n => (hF_closed n).preimage continuous_subtype_val
  have hA_disj : Set.univ.PairwiseDisjoint A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    exact Set.disjoint_iff.mp (hF_disj (Set.mem_univ i) (Set.mem_univ j) hij) ⟨hxi, hxj⟩
  have hA_union : (⋃ n, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_preimage]
    have hx_union : (x : ℝ) ∈ ⋃ n, F n := hF_union.symm ▸ x.property
    exact Set.mem_iUnion.mp hx_union
  let B : Set K := (⋃ n, interior (A n))ᶜ
  have hB_closed : IsClosed B := isClosed_compl_iff.mpr (isOpen_iUnion (fun n => isOpen_interior))
  have hB_nonempty : B.Nonempty := by
    by_contra hB_empty
    rw [Set.not_nonempty_iff_eq_empty] at hB_empty
    have h_univ : (⋃ n, interior (A n)) = Set.univ := by
      simpa [B] using congrArg compl hB_empty
    have hA0_open : IsOpen (A 0) := by
      have h_eq : A 0 = interior (A 0) := by
        apply Set.Subset.antisymm _ interior_subset
        intro x hx
        have hx_u : x ∈ ⋃ n, interior (A n) := h_univ ▸ Set.mem_univ x
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_u
        by_cases hn : n = 0
        · exact hn ▸ hxn
        · exfalso
          exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ 0) (Set.mem_univ n) (Ne.symm hn))
            ⟨hx, interior_subset hxn⟩
      rw [h_eq]
      exact isOpen_interior
    have hK_conn : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_Icc
    have hA0_clopen : IsClopen (A 0) := ⟨hA_closed 0, hA0_open⟩
    rcases isClopen_iff.mp hA0_clopen with h0 | h1
    · have h_mem : (⟨1, zero_le_one, le_refl 1⟩ : K) ∈ A 0 := by simp [A, F]
      rw [h0] at h_mem
      exact h_mem
    · have h_mem : (⟨0, le_refl 0, zero_le_one⟩ : K) ∈ A 0 := by
        rw [h1]; exact Set.mem_univ _
      simp [A, F] at h_mem
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
  have : Nonempty B := hB_nonempty.to_subtype
  have hB_cover : (⋃ n : ℕ, (Subtype.val ⁻¹' (A n) : Set B)) = Set.univ := by
    ext ⟨x, hxB⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hxu : x ∈ ⋃ n, A n := hA_union ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp hxu
  obtain ⟨n, hn_ne⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (hA_closed n).preimage continuous_subtype_val) hB_cover
  obtain ⟨⟨x, hxB⟩, hx_int⟩ := hn_ne
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hx_int
  obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.mem_comap.mp hx_int
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hV_nhds
  have hUB_sub : U ∩ B ⊆ A n := by
    intro y ⟨hyU, hyB⟩
    have hyV : (⟨y, hyB⟩ : B).val ∈ V := hU_sub hyU
    exact hV_sub hyV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  have hx_not_int : x ∉ interior (A n) := by
    intro h
    exact hxB (Set.mem_iUnion.mpr ⟨n, h⟩)
  have h_ball_not_sub : ¬ (Metric.ball x δ ⊆ A n) := by
    intro h_sub
    exact hx_not_int (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds x hδ_pos) h_sub))
  rw [Set.not_subset] at h_ball_not_sub
  obtain ⟨y, hy_ball, hy_not_An⟩ := h_ball_not_sub
  have hyU : y ∈ U := hδ_sub hy_ball
  have hy_not_B : y ∉ B := fun hyB => hy_not_An (hUB_sub ⟨hyU, hyB⟩)
  simp only [B, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hy_not_B
  obtain ⟨m, hym_int⟩ := hy_not_B
  have hym : y ∈ A m := interior_subset hym_int
  have hmn : m ≠ n := fun h => hy_not_An (h ▸ hym)
  have hxAn : x ∈ A n := hUB_sub ⟨hxU, hxB⟩
  have hxy_ne : x.val ≠ y.val := by
    intro h_eq
    have hxy : x = y := Subtype.ext h_eq
    exact hy_not_An (hxy ▸ hxAn)
  rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
  · let S : Set ℝ := Set.Icc x.val y.val ∩ F m
    have hS_ne : S.Nonempty := ⟨y.val, ⟨le_of_lt hxy, le_refl _⟩, hym⟩
    have hS_bdd : BddBelow S := ⟨x.val, fun t ht => ht.1.1⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hF_closed m)
    let z_val := sInf S
    have hz_mem : z_val ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hz_K : z_val ∈ K := hF_sub m hz_mem.2
    let z : K := ⟨z_val, hz_K⟩
    have hz_ball : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hy_dist : |y.val - x.val| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hy_ball
      have h1 : 0 ≤ z_val - x.val := sub_nonneg.mpr hz_mem.1.1
      have h2 : z_val - x.val ≤ y.val - x.val := sub_le_sub_right hz_mem.1.2 x.val
      rw [abs_of_nonneg h1]
      exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) hy_dist)
    have hz_lt : x.val < z_val := by
      apply lt_of_le_of_ne hz_mem.1.1
      intro heq
      have hxz : x = z := Subtype.ext heq
      have hxm : x ∈ A m := hxz ▸ hz_mem.2
      exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ n) (Set.mem_univ m) hmn.symm) ⟨hxAn, hxm⟩
    have hz_B : z ∈ B := by
      simp only [B, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro k hk_int
      by_cases hkm : k = m
      · rw [hkm] at hk_int
        rw [mem_interior_iff_mem_nhds] at hk_int
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hk_int
        let t_val := max x.val (z_val - ε / 2)
        have ht_ge_x : x.val ≤ t_val := le_max_left _ _
        have ht_lt_z : t_val < z_val := max_lt hz_lt (by linarith)
        have ht_le_y : t_val ≤ y.val := le_trans (le_of_lt ht_lt_z) hz_mem.1.2
        have ht_K : t_val ∈ K := ⟨le_trans x.property.1 ht_ge_x, le_trans ht_le_y y.property.2⟩
        let t : K := ⟨t_val, ht_K⟩
        have ht_ball : t ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt_z)]
          have : z_val - ε / 2 ≤ t_val := le_max_right _ _
          linarith
        have ht_Am : t ∈ A m := hε_sub ht_ball
        have ht_S : t_val ∈ S := ⟨⟨ht_ge_x, ht_le_y⟩, ht_Am⟩
        exact absurd (csInf_le hS_bdd ht_S) (not_le.mpr ht_lt_z)
      · have hzk : z ∈ A k := interior_subset hk_int
        have hzm : z ∈ A m := hz_mem.2
        exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ k) (Set.mem_univ m) hkm) ⟨hzk, hzm⟩
    have hz_An : z ∈ A n := hUB_sub ⟨hδ_sub hz_ball, hz_B⟩
    have hzm : z ∈ A m := hz_mem.2
    exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ n) (Set.mem_univ m) hmn.symm) ⟨hz_An, hzm⟩
  · let S : Set ℝ := Set.Icc y.val x.val ∩ F m
    have hS_ne : S.Nonempty := ⟨y.val, ⟨le_refl _, le_of_lt hyx⟩, hym⟩
    have hS_bdd : BddAbove S := ⟨x.val, fun t ht => ht.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hF_closed m)
    let z_val := sSup S
    have hz_mem : z_val ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hz_K : z_val ∈ K := hF_sub m hz_mem.2
    let z : K := ⟨z_val, hz_K⟩
    have hz_ball : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hy_dist : |y.val - x.val| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hy_ball
      have h1 : z_val - x.val ≤ 0 := sub_nonpos.mpr hz_mem.1.2
      have h2 : x.val - z_val ≤ x.val - y.val := sub_le_sub_left hz_mem.1.1 x.val
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz_mem.1.2)]
      rw [abs_sub_comm] at hy_dist
      exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) hy_dist)
    have hz_lt : z_val < x.val := by
      apply lt_of_le_of_ne hz_mem.1.2
      intro heq
      have hxz : x = z := Subtype.ext heq.symm
      have hxm : x ∈ A m := hxz ▸ hz_mem.2
      exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ n) (Set.mem_univ m) hmn.symm) ⟨hxAn, hxm⟩
    have hz_B : z ∈ B := by
      simp only [B, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro k hk_int
      by_cases hkm : k = m
      · rw [hkm] at hk_int
        rw [mem_interior_iff_mem_nhds] at hk_int
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hk_int
        let t_val := min x.val (z_val + ε / 2)
        have ht_le_x : t_val ≤ x.val := min_le_left _ _
        have hz_lt_t : z_val < t_val := lt_min hz_lt (by linarith)
        have hy_le_t : y.val ≤ t_val := le_trans hz_mem.1.1 (le_of_lt hz_lt_t)
        have ht_K : t_val ∈ K := ⟨le_trans y.property.1 hy_le_t, le_trans ht_le_x x.property.2⟩
        let t : K := ⟨t_val, ht_K⟩
        have ht_ball : t ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          rw [abs_of_pos (sub_pos.mpr hz_lt_t)]
          have : t_val ≤ z_val + ε / 2 := min_le_right _ _
          linarith
        have ht_Am : t ∈ A m := hε_sub ht_ball
        have ht_S : t_val ∈ S := ⟨⟨hy_le_t, ht_le_x⟩, ht_Am⟩
        exact absurd (le_csSup hS_bdd ht_S) (not_le.mpr hz_lt_t)
      · have hzk : z ∈ A k := interior_subset hk_int
        have hzm : z ∈ A m := hz_mem.2
        exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ k) (Set.mem_univ m) hkm) ⟨hzk, hzm⟩
    have hz_An : z ∈ A n := hUB_sub ⟨hδ_sub hz_ball, hz_B⟩
    have hzm : z ∈ A m := hz_mem.2
    exact Set.disjoint_iff.mp (hA_disj (Set.mem_univ n) (Set.mem_univ m) hmn.symm) ⟨hz_An, hzm⟩

/-- Exercise 1.2.10 (\[0,1) is not the countable union of pairwise disjoint closed intervals). -/
example : ¬ ∃ (I: ℕ → BoundedInterval), (∀ n, IsClosed (I n).toSet) ∧ (Set.univ.PairwiseDisjoint (fun n ↦ (I n).toSet) ) ∧ (⋃ n, (I n).toSet = Set.Ico 0 1) := by
  -- [Exercise solution]
  rintro ⟨I, hI_closed, hI_disj, hI_union⟩
  exact not_countable_disjoint_closed_Ico ⟨fun n => (I n).toSet, hI_closed, hI_disj, hI_union⟩

/-- Exercise 1.2.10, challenge version -/
example : ¬ ∃ (E: ℕ → Set ℝ), (∀ n, IsClosed (E n)) ∧ (Set.univ.PairwiseDisjoint (fun n ↦ (E n)) ) ∧ (⋃ n, (E n) = Set.Ico 0 1) := by
  -- [Exercise solution]
  exact not_countable_disjoint_closed_Ico

theorem Jordan_measurable.Lebesgue_measure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) : Lebesgue_measure E = hE.measure := by
  -- [Exercise solution]
  unfold _root_.Lebesgue_measure
  apply le_antisymm
  · rw [hE.eq_outer]
    exact Lebesgue_outer_measure_le_Jordan hE.1
  · apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    have h_lt : hE.measure - ε < Jordan_inner_measure E := by
      rw [← hE.eq_inner]
      linarith
    obtain ⟨A, hA, hAE, hA_gt⟩ := Jordan_inner_le h_lt
    have h_le : (hA.measure : EReal) ≤ Lebesgue_outer_measure E := by
      calc (hA.measure : EReal)
          = Lebesgue_outer_measure A := (Lebesgue_outer_measure.elementary A hA).symm
        _ ≤ Lebesgue_outer_measure E := Lebesgue_outer_measure.mono hAE
    have h_sub : (hE.measure : EReal) ≤ (hA.measure : EReal) + (ε : EReal) := by
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact h_sub.trans (add_le_add_left h_le _)

/-- Lemma 1.2.15(a) (Empty set has zero Lebesgue measure). The proof is missing. -/
@[simp]
theorem Lebesgue_measure.empty {d:ℕ} : Lebesgue_measure (∅: Set (EuclideanSpace' d)) = 0 :=
  -- Direct application of Lebesgue_outer_measure.of_empty since Lebesgue_measure = Lebesgue_outer_measure
  Lebesgue_outer_measure.of_empty d

/-- Helper: Countable additivity for compact sets.
    When all $`E_n` are compact and pairwise disjoint, $`m(⋃ E_n) = ∑' m(E_n)`.
    Key: compact disjoint sets have positive separation, so we can use Lemma 1.2.5. -/
private lemma Lebesgue_measure.countable_union_compact {d:ℕ} (hd : 0 < d)
    {E: ℕ → Set (EuclideanSpace' d)}
    (hcompact: ∀ n, IsCompact (E n))
    (hdisj: Set.univ.PairwiseDisjoint E) :
    Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (E n) := by
  -- Direction ≤: Countable subadditivity
  have h_le : Lebesgue_measure (⋃ n, E n) ≤ ∑' n, Lebesgue_measure (E n) :=
    Lebesgue_outer_measure.union_le E
  -- Direction ≥: For each N, m(⋃_{n<N} E_n) = ∑_{n<N} m(E_n) by finite additivity + separation
  have h_ge : ∑' n, Lebesgue_measure (E n) ≤ Lebesgue_measure (⋃ n, E n) := by
    -- For each N, by induction, m(⋃_{n≤N} E_n) = ∑_{n≤N} m(E_n)
    have h_finite_sum : ∀ N : ℕ, Lebesgue_measure (⋃ n ∈ Finset.range N, E n) =
        ∑ n ∈ Finset.range N, Lebesgue_measure (E n) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        -- ⋃ n ∈ ∅, E n = ∅
        have : (⋃ n ∈ (∅ : Finset ℕ), E n) = ∅ := by simp
        rw [this, Lebesgue_measure.empty]
      | succ N ih =>
        -- ⋃_{n<N+1} E_n = (⋃_{n<N} E_n) ∪ E_N
        have h_union_eq : (⋃ n ∈ Finset.range (N + 1), E n) =
            (⋃ n ∈ Finset.range N, E n) ∪ E N := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
          constructor
          · intro ⟨n, ⟨hn, hx⟩⟩
            by_cases hnN : n < N
            · left; exact ⟨n, ⟨hnN, hx⟩⟩
            · right
              have : n = N := Nat.eq_of_lt_succ_of_not_lt hn hnN
              rw [← this]; exact hx
          · intro h
            cases h with
            | inl hl =>
              obtain ⟨n, ⟨hn, hx⟩⟩ := hl
              exact ⟨n, ⟨Nat.lt_succ_of_lt hn, hx⟩⟩
            | inr hr => exact ⟨N, ⟨Nat.lt_succ_self N, hr⟩⟩
        rw [h_union_eq]
        -- The two parts are disjoint
        have h_disj_parts : (⋃ n ∈ Finset.range N, E n) ∩ E N = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro ⟨n, ⟨hn, hxn⟩⟩ hxN
          have hne : n ≠ N := Nat.ne_of_lt hn
          have hdisj_pair : Disjoint (E n) (E N) := hdisj (Set.mem_univ n) (Set.mem_univ N) hne
          exact Set.disjoint_iff.mp hdisj_pair ⟨hxn, hxN⟩
        -- The finite union is compact
        have hcompact_finite : IsCompact (⋃ n ∈ Finset.range N, E n) :=
          Finset.isCompact_biUnion _ (fun n _ => hcompact n)
        -- Use separation of compact disjoint sets
        by_cases h_empty_N : E N = ∅
        · -- If E_N is empty, the union doesn't change
          simp only [h_empty_N, Set.union_empty]
          rw [Finset.sum_range_succ, ih]
          simp [h_empty_N, Lebesgue_measure.empty]
        · by_cases h_empty_union : (⋃ n ∈ Finset.range N, E n) = ∅
          · simp only [h_empty_union, Set.empty_union, Finset.sum_range_succ]
            have h_sum_zero : ∑ n ∈ Finset.range N, Lebesgue_measure (E n) = 0 := by
              have h_all_empty : ∀ n ∈ Finset.range N, E n = ∅ := by
                intro n hn
                by_contra hne
                have hnonempty : (E n).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
                have hsub : (E n) ⊆ ⋃ n ∈ Finset.range N, E n := Set.subset_biUnion_of_mem hn
                rw [h_empty_union] at hsub
                obtain ⟨x, hx⟩ := hnonempty
                exact Set.notMem_empty x (hsub hx)
              apply Finset.sum_eq_zero
              intro n hn
              rw [h_all_empty n hn, Lebesgue_measure.empty]
            rw [h_sum_zero, zero_add]
          · -- Both parts are nonempty compact and disjoint
            have h_nonempty_N : (E N).Nonempty := Set.nonempty_iff_ne_empty.mpr h_empty_N
            have h_nonempty_union : (⋃ n ∈ Finset.range N, E n).Nonempty :=
              Set.nonempty_iff_ne_empty.mpr h_empty_union
            have h_sep : set_dist (⋃ n ∈ Finset.range N, E n) (E N) > 0 :=
              dist_of_disj_compact_pos _ _ h_nonempty_union h_nonempty_N hcompact_finite (hcompact N) h_disj_parts
            have h_add := Lebesgue_outer_measure.union_of_separated hd h_sep
            -- h_add : Lebesgue_outer_measure (...) = Lebesgue_outer_measure (...) + Lebesgue_outer_measure (E N)
            -- Since Lebesgue_measure = Lebesgue_outer_measure, we can use this directly
            calc Lebesgue_measure ((⋃ n ∈ Finset.range N, E n) ∪ E N)
                = Lebesgue_outer_measure ((⋃ n ∈ Finset.range N, E n) ∪ E N) := rfl
              _ = Lebesgue_outer_measure (⋃ n ∈ Finset.range N, E n) + Lebesgue_outer_measure (E N) := h_add
              _ = Lebesgue_measure (⋃ n ∈ Finset.range N, E n) + Lebesgue_measure (E N) := rfl
              _ = ∑ n ∈ Finset.range N, Lebesgue_measure (E n) + Lebesgue_measure (E N) := by rw [ih]
              _ = ∑ n ∈ Finset.range (N + 1), Lebesgue_measure (E n) := by rw [Finset.sum_range_succ]
    -- Now: ∑' m(E_n) = sup_N ∑_{n < N} m(E_n) ≤ sup_N m(⋃_{n < N} E_n) ≤ m(⋃ E_n)
    have h_mono : ∀ N : ℕ, (⋃ n ∈ Finset.range N, E n) ⊆ (⋃ n, E n) := by
      intro N x hx
      simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨n, ⟨_, hxn⟩⟩ := hx
      exact ⟨n, hxn⟩
    have h_sum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, Lebesgue_measure (E n) ≤
        Lebesgue_measure (⋃ n, E n) := by
      intro N
      rw [← h_finite_sum N]
      exact Lebesgue_outer_measure.mono (h_mono N)
    -- All measures are nonnegative (by definition of outer measure)
    have h_nn : ∀ n, 0 ≤ Lebesgue_measure (E n) := fun _ => Lebesgue_outer_measure.nonneg _
    exact EReal.tsum_le_of_sum_range_le_of_nonneg h_nn h_sum_le
  exact le_antisymm h_le h_ge

/-- Helper: Countable additivity for bounded sets.
    Following the textbook approach: Use ε/2ⁿ trick with inner regularity (Exercise 1.2.7).
    For bounded measurable $`E_n`, find compact $`K_n ⊆ E_n` with $`m(E_n) ≤ m(K_n) + ε/2^(n+1)`.
    The $`K_n` are pairwise disjoint (since $`K_n ⊆ E_n`), so $`m(⋃ K_n) = ∑' m(K_n)` by compact case,
    and $`m(⋃ E_n) ≥ m(⋃ K_n) = ∑' m(K_n) ≥ ∑' m(E_n) - ε`. Let ε → 0. -/
private lemma Lebesgue_measure.countable_union_bounded {d:ℕ} (hd : 0 < d)
    {E: ℕ → Set (EuclideanSpace' d)}
    (hmes: ∀ n, LebesgueMeasurable (E n))
    (hbdd: ∀ n, Bornology.IsBounded (E n))
    (hdisj: Set.univ.PairwiseDisjoint E) :
    Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (E n) := by
  -- Direction ≤: Countable subadditivity (always holds)
  have h_le : Lebesgue_measure (⋃ n, E n) ≤ ∑' n, Lebesgue_measure (E n) :=
    Lebesgue_outer_measure.union_le E
  -- Direction ≥: Use ε/2ⁿ trick with compact approximation
  have h_ge : ∑' n, Lebesgue_measure (E n) ≤ Lebesgue_measure (⋃ n, E n) := by
    -- Each bounded set has finite measure
    have h_finite : ∀ n, Lebesgue_measure (E n) ≠ ⊤ := by
      intro n
      have h_closure_compact : IsCompact (closure (E n)) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbdd n).closure
      have h_closure_finite : Lebesgue_measure (closure (E n)) ≠ ⊤ :=
        Lebesgue_outer_measure.finite_of_compact h_closure_compact
      have h_mono_closure : Lebesgue_measure (E n) ≤ Lebesgue_measure (closure (E n)) :=
        Lebesgue_outer_measure.mono subset_closure
      intro h_eq_top
      rw [h_eq_top] at h_mono_closure
      exact h_closure_finite (eq_top_iff.mpr h_mono_closure)
    -- Use ε-characterization: prove ∑' m(E_n) ≤ m(⋃ E_n) + ε for all ε > 0
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    -- Extract TFAE condition (4): inner approximation by closed sets
    have h_TFAE := fun n => LebesgueMeasurable.TFAE (E n)
    -- Condition (1) → Condition (4): For measurable E, closed F ⊆ E with m(E \ F) ≤ δ
    have h_inner : ∀ n, ∀ δ > (0 : EReal), ∃ F : Set (EuclideanSpace' d),
        IsClosed F ∧ F ⊆ E n ∧ Lebesgue_outer_measure (E n \ F) ≤ δ := by
      intro n δ hδ
      have h_tfae := h_TFAE n
      -- TFAE gives us: (1) ↔ (4)
      -- Condition (1) is hmes n : LebesgueMeasurable (E n)
      -- Condition (4) is ∀ ε > 0, ∃ F closed, F ⊆ E, m(E \ F) ≤ ε
      have h_14 : LebesgueMeasurable (E n) →
          (∀ ε > 0, ∃ F : Set (EuclideanSpace' d), IsClosed F ∧ F ⊆ E n ∧
            Lebesgue_outer_measure (E n \ F) ≤ ε) := by
        have := List.TFAE.out h_tfae 1 4
        exact this.mp
      exact h_14 (hmes n) δ hδ
    -- Choose ε_n = ε / 2^{n+1} for each n
    -- For each n, get compact K_n ⊆ E_n with m(E_n) ≤ m(K_n) + ε/2^{n+1}
    have h_eps_pos : ∀ n, (0 : EReal) < ε / 2^(n+1) := by
      intro n
      have h_pow_pos : (0 : ℝ) < 2^(n+1) := by positivity
      have h_eps_over_pow : (0 : ℝ) < ε / 2^(n+1) := by positivity
      -- ε/2^(n+1) > 0 by straightforward calculation
      calc (0 : EReal) < (ε / 2^(n+1) : ℝ) := EReal.coe_pos.mpr h_eps_over_pow
        _ = (ε : EReal) / (2^(n+1) : ℝ) := by rw [EReal.coe_div]
        _ = (ε : EReal) / (2 : EReal)^(n+1) := by simp only [EReal.coe_pow]; rfl
    choose F hF using fun n => h_inner n (ε / 2^(n+1)) (h_eps_pos n)
    -- F_n is closed (from h_inner), bounded (since F_n ⊆ E_n and E_n bounded), hence compact
    have hF_compact : ∀ n, IsCompact (F n) := by
      intro n
      have hF_closed : IsClosed (F n) := (hF n).1
      have hF_bdd : Bornology.IsBounded (F n) :=
        Bornology.IsBounded.subset (hbdd n) (hF n).2.1
      exact Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd
    -- F_n are pairwise disjoint (since F_n ⊆ E_n and E_n are pairwise disjoint)
    have hF_disj : Set.univ.PairwiseDisjoint F := by
      intro i _ j _ hij
      have hE_disj : Disjoint (E i) (E j) := hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      exact Set.disjoint_of_subset_left (hF i).2.1 (Set.disjoint_of_subset_right (hF j).2.1 hE_disj)
    -- By the compact case: m(⋃ F_n) = ∑' m(F_n)
    have h_compact_case : Lebesgue_measure (⋃ n, F n) = ∑' n, Lebesgue_measure (F n) :=
      Lebesgue_measure.countable_union_compact hd hF_compact hF_disj
    -- Key inequality: m(E_n) ≤ m(F_n) + ε/2^{n+1}
    have h_approx : ∀ n, Lebesgue_measure (E n) ≤ Lebesgue_measure (F n) + ε / 2^(n+1) := by
      intro n
      -- E_n = F_n ∪ (E_n \ F_n), and F_n ⊆ E_n
      -- By monotonicity and subadditivity: m(E_n) ≤ m(F_n) + m(E_n \ F_n) ≤ m(F_n) + ε/2^{n+1}
      have h_partition : E n = F n ∪ (E n \ F n) := (Set.union_sdiff_cancel (hF n).2.1).symm
      -- Binary subadditivity: m(A ∪ B) ≤ m(A) + m(B)
      have h_binary_subadd : Lebesgue_measure (F n ∪ (E n \ F n)) ≤
          Lebesgue_measure (F n) + Lebesgue_measure (E n \ F n) := by
        -- Use finite_union_le with Fin 2
        let S : Fin 2 → Set (EuclideanSpace' d) := ![F n, E n \ F n]
        have h_eq : F n ∪ (E n \ F n) = ⋃ i : Fin 2, S i := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, S]
          constructor
          · intro h
            cases h with
            | inl hF => exact ⟨0, by simp [hF]⟩
            | inr hDiff => exact ⟨1, by simp [hDiff]⟩
          · intro ⟨i, hi⟩
            fin_cases i
            · left; exact hi
            · right; exact hi
        rw [h_eq]
        calc Lebesgue_measure (⋃ i : Fin 2, S i)
            ≤ ∑ i : Fin 2, Lebesgue_outer_measure (S i) := Lebesgue_outer_measure.finite_union_le S
          _ = Lebesgue_outer_measure (S 0) + Lebesgue_outer_measure (S 1) := Fin.sum_univ_two _
          _ = Lebesgue_measure (F n) + Lebesgue_measure (E n \ F n) := by simp only [S]; rfl
      calc Lebesgue_measure (E n) = Lebesgue_measure (F n ∪ (E n \ F n)) := by
            conv_lhs => rw [h_partition]
        _ ≤ Lebesgue_measure (F n) + Lebesgue_measure (E n \ F n) := h_binary_subadd
        _ ≤ Lebesgue_measure (F n) + ε / 2^(n+1) := by
          apply add_le_add_right
          exact (hF n).2.2
    -- Sum the approximations: ∑' m(E_n) ≤ ∑' m(F_n) + ∑' (ε/2^{n+1}) = ∑' m(F_n) + ε
    have h_sum_eps : ∑' n, (ε / (2 : EReal)^(n+1)) = ε := by
      -- ∑_{n=0}^∞ ε/2^{n+1} = ε · ∑_{n=0}^∞ 1/2^{n+1} = ε · 1 = ε
      -- First show (2 : EReal)^k = ((2^k : ℝ) : EReal) by induction
      have h2_eq : ∀ k : ℕ, (2 : EReal) ^ k = ((2 ^ k : ℝ) : EReal) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => simp only [pow_succ]; rw [ih]; push_cast; rfl
      -- Show EReal division equals Real division coerced
      have h_eq : ∀ n, (ε : EReal) / (2 : EReal) ^ (n + 1) = ((ε / (2 : ℝ)^(n+1)) : ℝ) := fun n => by
        rw [h2_eq (n + 1), ← EReal.coe_div]
      -- Summability and non-negativity for Real series
      have h_nn : ∀ n, 0 ≤ ε / (2 : ℝ)^(n+1) := fun n => by positivity
      have h_sum : Summable (fun n => ε / (2 : ℝ)^(n+1)) := by
        have h_eq_fn : (fun n => ε / (2 : ℝ)^(n+1)) = (fun n => ε/2 * (1/2 : ℝ)^n) := by
          ext n
          have h2 : (2 : ℝ) ^ (n+1) = 2 * 2^n := by ring
          field_simp [h2]; ring_nf; simp
        rw [h_eq_fn]
        exact summable_geometric_two.mul_left (ε/2)
      simp_rw [h_eq, ← EReal.coe_tsum_of_nonneg h_nn h_sum, tsum_geometric_eps ε hε]
    -- ∑' m(E_n) ≤ ∑' m(F_n) + ε
    have h_tsum_approx : ∑' n, Lebesgue_measure (E n) ≤ ∑' n, Lebesgue_measure (F n) + ε := by
      -- Lift to ENNReal where tsum_le_tsum and tsum_add work cleanly
      let mE_enn : ℕ → ENNReal := fun n => (Lebesgue_measure (E n)).toENNReal
      let mF_enn : ℕ → ENNReal := fun n => (Lebesgue_measure (F n)).toENNReal
      let eps_enn : ℕ → ENNReal := fun n => ((ε : EReal) / 2 ^ (n + 1)).toENNReal
      have h_mE_nn : ∀ n, 0 ≤ Lebesgue_measure (E n) := fun n => Lebesgue_outer_measure.nonneg (E n)
      have h_mF_nn : ∀ n, 0 ≤ Lebesgue_measure (F n) := fun n => Lebesgue_outer_measure.nonneg (F n)
      have h_eps_nn : ∀ n, (0 : EReal) ≤ (ε : EReal) / 2 ^ (n + 1) := fun n => le_of_lt (h_eps_pos n)
      -- Coerce back: x = x.toENNReal for non-negative EReal
      have h_mE_coe : ∀ n, Lebesgue_measure (E n) = (mE_enn n : EReal) := fun n =>
        (EReal.coe_toENNReal (h_mE_nn n)).symm
      have h_mF_coe : ∀ n, Lebesgue_measure (F n) = (mF_enn n : EReal) := fun n =>
        (EReal.coe_toENNReal (h_mF_nn n)).symm
      have h_eps_coe : ∀ n, (ε : EReal) / 2 ^ (n + 1) = (eps_enn n : EReal) := fun n =>
        (EReal.coe_toENNReal (h_eps_nn n)).symm
      -- In ENNReal: h_approx gives mE_enn n ≤ mF_enn n + eps_enn n
      have h_approx_enn : ∀ n, mE_enn n ≤ mF_enn n + eps_enn n := by
        intro n
        have h := h_approx n
        rw [h_mE_coe, h_mF_coe, h_eps_coe] at h
        rw [← EReal.coe_ennreal_add] at h
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h
      -- ENNReal tsum_le_tsum: ∑' mE_enn ≤ ∑' (mF_enn + eps_enn)
      have h_tsum_le : ∑' n, mE_enn n ≤ ∑' n, (mF_enn n + eps_enn n) :=
        ENNReal.tsum_le_tsum h_approx_enn
      -- ENNReal tsum_add: ∑' (mF_enn + eps_enn) = ∑' mF_enn + ∑' eps_enn
      have h_tsum_add : ∑' n, (mF_enn n + eps_enn n) = ∑' n, mF_enn n + ∑' n, eps_enn n :=
        ENNReal.tsum_add
      -- Coerce back to EReal
      simp_rw [h_mE_coe, h_mF_coe]
      -- Use continuous coercion to lift tsum results
      have h_cont : Continuous (fun x : ENNReal => (x : EReal)) := continuous_coe_ennreal_ereal
      let φ : ENNReal →+ EReal := {
        toFun := (↑·)
        map_zero' := rfl
        map_add' := EReal.coe_ennreal_add
      }
      have h_tsum_mE : ∑' n, (mE_enn n : EReal) = φ (∑' n, mE_enn n) :=
        (Summable.map_tsum ENNReal.summable φ h_cont).symm
      have h_tsum_mF : ∑' n, (mF_enn n : EReal) = φ (∑' n, mF_enn n) :=
        (Summable.map_tsum ENNReal.summable φ h_cont).symm
      have h_tsum_eps : ∑' n, (eps_enn n : EReal) = φ (∑' n, eps_enn n) :=
        (Summable.map_tsum ENNReal.summable φ h_cont).symm
      rw [h_tsum_mE, h_tsum_mF]
      -- Show φ (∑' mE_enn) ≤ φ (∑' mF_enn) + ε
      calc φ (∑' n, mE_enn n)
          ≤ φ (∑' n, (mF_enn n + eps_enn n)) := by
            apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_tsum_le
        _ = φ (∑' n, mF_enn n + ∑' n, eps_enn n) := by rw [h_tsum_add]
        _ = φ (∑' n, mF_enn n) + φ (∑' n, eps_enn n) := φ.map_add _ _
        _ = φ (∑' n, mF_enn n) + ∑' n, (eps_enn n : EReal) := by rw [← h_tsum_eps]
        _ = φ (∑' n, mF_enn n) + ∑' n, (ε : EReal) / 2 ^ (n + 1) := by simp_rw [← h_eps_coe]
        _ = φ (∑' n, mF_enn n) + ε := by rw [h_sum_eps]
    -- m(⋃ F_n) ≤ m(⋃ E_n) by monotonicity (since F_n ⊆ E_n)
    have h_union_mono : Lebesgue_measure (⋃ n, F n) ≤ Lebesgue_measure (⋃ n, E n) := by
      apply Lebesgue_outer_measure.mono
      apply Set.iUnion_mono
      intro n
      exact (hF n).2.1
    -- Combine: ∑' m(E_n) ≤ ∑' m(F_n) + ε = m(⋃ F_n) + ε ≤ m(⋃ E_n) + ε
    calc ∑' n, Lebesgue_measure (E n)
        ≤ ∑' n, Lebesgue_measure (F n) + ε := h_tsum_approx
      _ = Lebesgue_measure (⋃ n, F n) + ε := by rw [h_compact_case]
      _ ≤ Lebesgue_measure (⋃ n, E n) + ε := add_le_add_left h_union_mono ε
  exact le_antisymm h_le h_ge

/-- Lemma 1.2.15(b) (Countable additivity).
    Strategy: `m(⋃ E_n) = ∑' m(E_n)` for pairwise disjoint measurable sets.
    - Direction ≤: Countable subadditivity ({name}`Lebesgue_outer_measure.union_le`)
    - Direction ≥: Decompose ℝᵈ into annuli Aₘ, express each `E_n = ⋃_m (E_n ∩ Aₘ)`,
      apply bounded case to the doubly-indexed family $`(E_n ∩ Aₘ)`. -/
theorem Lebesgue_measure.countable_union {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} (hmes: ∀ n, LebesgueMeasurable (E n)) (hdisj: Set.univ.PairwiseDisjoint E) : Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (E n) := by
  -- Direction ≤: Countable subadditivity
  have h_le : Lebesgue_measure (⋃ n, E n) ≤ ∑' n, Lebesgue_measure (E n) :=
    Lebesgue_outer_measure.union_le E
  -- Direction ≥: Use annuli decomposition for general case
  have h_ge : ∑' n, Lebesgue_measure (E n) ≤ Lebesgue_measure (⋃ n, E n) := by
    -- Handle d = 0 case separately (trivial)
    by_cases hd : d = 0
    · -- In dimension 0, the space is a singleton (Subsingleton), so any pairwise disjoint
      -- family has at most one nonempty set. The sum equals the measure of the union.
      subst hd
      haveI : Subsingleton (EuclideanSpace' 0) := inferInstance
      -- Each E n is either ∅ or univ (the singleton). For disjoint sets, at most one is nonempty.
      by_cases h_empty : ∀ n, E n = ∅
      · -- All sets are empty: both sides are 0
        simp_rw [h_empty, Set.iUnion_empty]
        simp only [Lebesgue_measure.empty, tsum_zero, le_refl]
      · -- At least one E n is nonempty; by disjointness in a subsingleton, exactly one
        push Not at h_empty
        obtain ⟨n₀, hn₀⟩ := h_empty
        -- In a Subsingleton, a nonempty set equals univ
        have hE_univ : E n₀ = Set.univ := by
          ext x
          simp only [Set.mem_univ, iff_true]
          exact Subsingleton.mem_iff_nonempty.mpr hn₀
        -- All other E m must be empty (disjoint from E n₀ = univ)
        have hE_empty : ∀ m, m ≠ n₀ → E m = ∅ := by
          intro m hm
          have hdisj' : Disjoint (E n₀) (E m) := hdisj (Set.mem_univ n₀) (Set.mem_univ m) hm.symm
          rw [hE_univ, Set.disjoint_iff] at hdisj'
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have : x ∈ Set.univ ∩ E m := ⟨Set.mem_univ x, hx⟩
          exact Set.notMem_empty x (hdisj' this)
        -- The union equals E n₀
        have h_union : (⋃ n, E n) = E n₀ := by
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · intro ⟨n, hxn⟩
            by_cases hn : n = n₀
            · exact hn ▸ hxn
            · rw [hE_empty n hn] at hxn
              exact (Set.notMem_empty x hxn).elim
          · intro hx
            exact ⟨n₀, hx⟩
        -- The sum has only one nonzero term
        have h_sum : ∑' n, Lebesgue_measure (E n) = Lebesgue_measure (E n₀) := by
          apply tsum_eq_single n₀
          intro m hm
          rw [hE_empty m hm, Lebesgue_measure.empty]
        rw [h_sum, h_union]
    · -- For d ≥ 1, use the annuli decomposition from the textbook
      push Not at hd
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      -- Define annuli: A_m = { x : m ≤ |x| < m+1 } for m ≥ 0
      -- Then ℝᵈ = ⋃_m A_m (disjoint union) and each A_m is bounded
      let A : ℕ → Set (EuclideanSpace' d) := fun m =>
        { x | (m : ℝ) ≤ ‖x‖ ∧ ‖x‖ < m + 1 }
      -- Each annulus is bounded
      have hA_bdd : ∀ m, Bornology.IsBounded (A m) := by
        intro m
        rw [Metric.isBounded_iff_subset_closedBall 0]
        use m + 1
        intro x hx
        simp only [Metric.mem_closedBall, dist_zero_right, A, Set.mem_ofPred_eq] at hx ⊢
        exact le_of_lt hx.2
      -- The annuli cover all of ℝᵈ
      have hA_cover : ∀ x : EuclideanSpace' d, ∃ m, x ∈ A m := by
        intro x
        use ⌊‖x‖⌋₊
        simp only [A, Set.mem_ofPred_eq]
        constructor
        · exact Nat.floor_le (norm_nonneg x)
        · exact Nat.lt_floor_add_one ‖x‖
      -- The annuli are pairwise disjoint
      have hA_disj : Set.univ.PairwiseDisjoint A := by
        intro i _ j _ hij
        simp only [Function.onFun, Set.disjoint_iff]
        intro x ⟨hi, hj⟩
        simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false] at hi hj ⊢
        by_cases h : i < j
        · have h1 : (j : ℝ) ≤ ‖x‖ := hj.1
          have h2 : ‖x‖ < i + 1 := hi.2
          have h3 : (j : ℝ) < i + 1 := lt_of_le_of_lt h1 h2
          have h4 : j < i + 1 := by exact_mod_cast h3
          omega
        · push Not at h
          have hji : j < i := lt_of_le_of_ne h (Ne.symm hij)
          have h1 : (i : ℝ) ≤ ‖x‖ := hi.1
          have h2 : ‖x‖ < j + 1 := hj.2
          have h3 : (i : ℝ) < j + 1 := lt_of_le_of_lt h1 h2
          have h4 : i < j + 1 := by exact_mod_cast h3
          omega
      -- Define the doubly-indexed family E'(n,m) = E_n ∩ A_m
      let E' : ℕ × ℕ → Set (EuclideanSpace' d) := fun ⟨n, m⟩ => E n ∩ A m
      -- E' is measurable (intersection of measurable and Borel sets)
      have hE'_mes : ∀ p, LebesgueMeasurable (E' p) := by
        intro ⟨n, m⟩
        -- E n is measurable, A m is Borel (hence measurable)
        have hA_meas : LebesgueMeasurable (A m) := by
          -- A m = { x | m ≤ ‖x‖ } ∩ { x | ‖x‖ < m + 1 }
          -- { x | m ≤ ‖x‖ } is closed, { x | ‖x‖ < m + 1 } is open
          have h1 : IsClosed { x : EuclideanSpace' d | (m : ℝ) ≤ ‖x‖ } :=
            isClosed_le continuous_const continuous_norm
          have h2 : IsOpen { x : EuclideanSpace' d | ‖x‖ < (m : ℝ) + 1 } :=
            isOpen_lt continuous_norm continuous_const
          have heq : A m = { x | (m : ℝ) ≤ ‖x‖ } ∩ { x | ‖x‖ < (m : ℝ) + 1 } := by
            ext x; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
          rw [heq]
          exact LebesgueMeasurable.inter h1.measurable h2.measurable
        exact LebesgueMeasurable.inter (hmes n) hA_meas
      -- E' is bounded (subset of bounded A_m)
      have hE'_bdd : ∀ p, Bornology.IsBounded (E' p) := by
        intro ⟨n, m⟩
        exact Bornology.IsBounded.subset (hA_bdd m) Set.inter_subset_right
      -- E' is pairwise disjoint
      have hE'_disj : Set.univ.PairwiseDisjoint E' := by
        intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ hne
        simp only [E', Function.onFun]
        by_cases hn : n₁ = n₂
        · -- Same n, different m: disjoint by annuli
          subst hn
          have hm : m₁ ≠ m₂ := by
            intro heq
            exact hne (Prod.ext rfl heq)
          have hA_disj' : Disjoint (A m₁) (A m₂) :=
            hA_disj (Set.mem_univ m₁) (Set.mem_univ m₂) hm
          exact Set.disjoint_of_subset_left Set.inter_subset_right
            (Set.disjoint_of_subset_right Set.inter_subset_right hA_disj')
        · -- Different n: disjoint by original family
          have hE_disj' : Disjoint (E n₁) (E n₂) :=
            hdisj (Set.mem_univ n₁) (Set.mem_univ n₂) hn
          exact Set.disjoint_of_subset_left Set.inter_subset_left
            (Set.disjoint_of_subset_right Set.inter_subset_left hE_disj')
      -- ⋃_n E_n = ⋃_p E' p (reindex the union)
      have h_union_eq : (⋃ n, E n) = ⋃ p, E' p := by
        ext x
        simp only [Set.mem_iUnion, E']
        constructor
        · intro ⟨n, hx⟩
          obtain ⟨m, hm⟩ := hA_cover x
          exact ⟨⟨n, m⟩, ⟨hx, hm⟩⟩
        · intro ⟨⟨n, m⟩, hx⟩
          exact ⟨n, hx.1⟩
      -- Apply countable_union_bounded to E' (reindexed as ℕ via equivalence ℕ × ℕ ≃ ℕ)
      -- Step 1: Reindex E' to E'' : ℕ → Set using Nat.pairEquiv
      let e := Nat.pairEquiv.symm  -- e : ℕ ≃ ℕ × ℕ
      let E'' : ℕ → Set (EuclideanSpace' d) := fun k => E' (e k)
      -- Step 2: E'' inherits measurability, boundedness, and disjointness
      have hE''_mes : ∀ k, LebesgueMeasurable (E'' k) := fun k => hE'_mes (e k)
      have hE''_bdd : ∀ k, Bornology.IsBounded (E'' k) := fun k => hE'_bdd (e k)
      have hE''_disj : Set.univ.PairwiseDisjoint E'' := by
        intro i _ j _ hij
        simp only [E'', Function.onFun]
        have hne : e i ≠ e j := by
          intro heq
          apply hij
          exact e.injective heq
        exact hE'_disj (Set.mem_univ (e i)) (Set.mem_univ (e j)) hne
      -- Step 3: The unions are equal
      have h_union_E'' : (⋃ p, E' p) = ⋃ k, E'' k := by
        ext x
        simp only [Set.mem_iUnion, E'']
        constructor
        · intro ⟨p, hp⟩
          use e.symm p
          simp [hp]
        · intro ⟨k, hk⟩
          use e k
      -- Step 4: Apply countable_union_bounded to E''
      have h_E''_eq : Lebesgue_measure (⋃ k, E'' k) = ∑' k, Lebesgue_measure (E'' k) :=
        Lebesgue_measure.countable_union_bounded hd_pos hE''_mes hE''_bdd hE''_disj
      -- Step 5: Relate sums: ∑' k, m(E'' k) = ∑' p, m(E' p) by reindexing
      have h_tsum_reindex : ∑' k, Lebesgue_measure (E'' k) = ∑' p, Lebesgue_measure (E' p) := by
        rw [show (∑' p, Lebesgue_measure (E' p)) = ∑' k, Lebesgue_measure (E' (e k)) from
          (Equiv.tsum_eq e (fun p => Lebesgue_measure (E' p))).symm]
      -- Step 6: Relate ∑' n, m(E n) to ∑' p, m(E' p)
      -- Each E n = ⋃ k, (E n ∩ A k) is a disjoint union of bounded measurable sets
      -- So m(E n) = ∑' k, m(E n ∩ A k) by countable_union_bounded
      have h_En_decomp : ∀ n, Lebesgue_measure (E n) = ∑' k, Lebesgue_measure (E n ∩ A k) := by
        intro n
        -- Define the family for fixed n
        let F : ℕ → Set (EuclideanSpace' d) := fun k => E n ∩ A k
        have hF_eq : E n = ⋃ k, F k := by
          ext x
          simp only [F, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro hx
            obtain ⟨k, hk⟩ := hA_cover x
            exact ⟨k, hx, hk⟩
          · intro ⟨k, hx, _⟩
            exact hx
        have hF_mes : ∀ k, LebesgueMeasurable (F k) := fun k => hE'_mes (n, k)
        have hF_bdd : ∀ k, Bornology.IsBounded (F k) := fun k => hE'_bdd (n, k)
        have hF_disj : Set.univ.PairwiseDisjoint F := by
          intro k₁ _ k₂ _ hk
          simp only [F, Function.onFun]
          have hA_disj' : Disjoint (A k₁) (A k₂) :=
            hA_disj (Set.mem_univ k₁) (Set.mem_univ k₂) hk
          exact Set.disjoint_of_subset_right Set.inter_subset_right
            (Set.disjoint_of_subset_left Set.inter_subset_right hA_disj')
        calc Lebesgue_measure (E n)
            = Lebesgue_measure (⋃ k, F k) := by rw [hF_eq]
          _ = ∑' k, Lebesgue_measure (F k) :=
              Lebesgue_measure.countable_union_bounded hd_pos hF_mes hF_bdd hF_disj
          _ = ∑' k, Lebesgue_measure (E n ∩ A k) := rfl
      -- Step 7: Now relate the double sum to the product sum
      -- ∑' n, m(E n) = ∑' n, ∑' k, m(E n ∩ A k) = ∑' (n,k), m(E n ∩ A k) = ∑' p, m(E' p)
      have h_sum_eq : ∑' n, Lebesgue_measure (E n) = ∑' p, Lebesgue_measure (E' p) := by
        simp_rw [h_En_decomp]
        -- Need: ∑' n, ∑' k, m(E n ∩ A k) = ∑' p, m(E' p)
        -- Simplify the inner sums to use E'
        have h_eq : ∀ n k, Lebesgue_measure (E n ∩ A k) = Lebesgue_measure (E' (n, k)) := by
          intro n k; simp only [E']
        simp_rw [h_eq]
        -- Now need: ∑' n, ∑' k, m(E' (n, k)) = ∑' p, m(E' p)
        -- Lift to ENNReal where tsum_prod' works unconditionally
        -- Define ENNReal version: f_enn p = m(E' p).toENNReal
        let f_enn : ℕ × ℕ → ENNReal := fun p => (Lebesgue_measure (E' p)).toENNReal
        -- Lebesgue measure is non-negative, so toENNReal is well-defined
        have hf_nn : ∀ p, 0 ≤ Lebesgue_measure (E' p) := fun p => Lebesgue_outer_measure.nonneg (E' p)
        -- ENNReal.tsum_prod' gives: ∑' p, f_enn p = ∑' n, ∑' k, f_enn (n, k)
        have h_enn_prod : ∑' n, ∑' k, f_enn (n, k) = ∑' p, f_enn p := ENNReal.tsum_prod'.symm
        -- Coerce back to EReal: For non-negative EReal, x = (x.toENNReal : EReal)
        have h_coe : ∀ p, Lebesgue_measure (E' p) = (f_enn p : EReal) := by
          intro p
          simp only [f_enn]
          exact (EReal.coe_toENNReal (hf_nn p)).symm
        simp_rw [h_coe]
        -- Now need: ∑' n, ∑' k, (f_enn (n, k) : EReal) = ∑' p, (f_enn p : EReal)
        -- Use continuous coercion from ENNReal to EReal
        have h_cont : Continuous (fun x : ENNReal => (x : EReal)) := continuous_coe_ennreal_ereal
        -- Define coercion as AddMonoidHom
        let φ : ENNReal →+ EReal := {
          toFun := (↑·)
          map_zero' := rfl
          map_add' := EReal.coe_ennreal_add
        }
        -- Map tsum through coercion using Summable.map_tsum
        -- For ENNReal, Summable always holds
        have h_map_outer : ∑' p, (f_enn p : EReal) = φ (∑' p, f_enn p) :=
          (Summable.map_tsum ENNReal.summable φ h_cont).symm
        have h_map_inner : ∀ n, ∑' k, (f_enn (n, k) : EReal) = φ (∑' k, f_enn (n, k)) := by
          intro n
          exact (Summable.map_tsum ENNReal.summable φ h_cont).symm
        have h_map_double : ∑' n, φ (∑' k, f_enn (n, k)) = φ (∑' n, ∑' k, f_enn (n, k)) :=
          (Summable.map_tsum ENNReal.summable φ h_cont).symm
        simp_rw [h_map_inner]
        rw [h_map_double, h_map_outer, h_enn_prod]
      -- Final step: combine everything
      calc ∑' n, Lebesgue_measure (E n)
          = ∑' p, Lebesgue_measure (E' p) := h_sum_eq
        _ = ∑' k, Lebesgue_measure (E'' k) := h_tsum_reindex.symm
        _ = Lebesgue_measure (⋃ k, E'' k) := h_E''_eq.symm
        _ = Lebesgue_measure (⋃ p, E' p) := by rw [← h_union_E'']
        _ = Lebesgue_measure (⋃ n, E n) := by rw [← h_union_eq]
        _ ≤ Lebesgue_measure (⋃ n, E n) := le_refl _
  exact le_antisymm h_le h_ge

theorem Lebesgue_measure.finite_union {d n:ℕ} {E: Fin n → Set (EuclideanSpace' d)} (hmes: ∀ n, LebesgueMeasurable (E n)) (hdisj: Set.univ.PairwiseDisjoint E) : Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (E n) := by
  -- Strategy: Extend E to ℕ-indexed family by padding with empty sets, then use countable_union
  -- Define E' : ℕ → Set by E'(k) = E(k) if k < n, else ∅
  let E' : ℕ → Set (EuclideanSpace' d) := fun k =>
    if h : k < n then E ⟨k, h⟩ else ∅

  -- The union over Fin n equals the union over ℕ with E'
  have h_union : (⋃ i : Fin n, E i) = (⋃ k, E' k) := by
    ext x
    simp only [Set.mem_iUnion, E']
    constructor
    · intro ⟨i, hi⟩
      use i.val
      simp [hi]
    · intro ⟨k, hx⟩
      by_cases hk : k < n
      · use ⟨k, hk⟩
        simpa [dite_eq_left hk] using hx
      · simp [dite_eq_right hk] at hx

  -- E' is measurable (E(k) is measurable, ∅ is measurable)
  have hmes' : ∀ k, LebesgueMeasurable (E' k) := by
    intro k
    simp only [E']
    by_cases hk : k < n
    · simp [dite_eq_left hk]
      exact hmes ⟨k, hk⟩
    · simp [dite_eq_right hk]
      exact LebesgueMeasurable.empty

  -- E' is pairwise disjoint
  have hdisj' : Set.univ.PairwiseDisjoint E' := by
    intro i _ j _ hij
    simp only [E', Function.onFun]
    by_cases hi : i < n <;> by_cases hj : j < n
    · simp only [dite_eq_left hi, dite_eq_left hj]
      have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := by
        intro heq
        apply hij
        exact congrArg Fin.val heq
      exact hdisj (Set.mem_univ _) (Set.mem_univ _) hne
    · simp only [dite_eq_left hi, dite_eq_right hj]
      exact disjoint_bot_right
    · simp only [dite_eq_right hi, dite_eq_left hj]
      exact disjoint_bot_left
    · simp only [dite_eq_right hi, dite_eq_right hj]
      exact disjoint_bot_left

  -- Apply countable_union
  rw [h_union, Lebesgue_measure.countable_union hmes' hdisj']

  -- The tsum over ℕ equals the tsum over Fin n (since E' k = ∅ for k ≥ n)
  have h_empty : ∀ k ≥ n, E' k = ∅ := fun k hk => dite_eq_right (not_lt.mpr hk)
  have h_measure_empty : ∀ k ≥ n, Lebesgue_measure (E' k) = 0 := by
    intro k hk
    rw [h_empty k hk, Lebesgue_measure.empty]

  -- Convert tsum over ℕ to tsum over Fin n
  -- Key: E' k = E ⟨k, h⟩ for k < n, and E' k = ∅ for k ≥ n

  -- Direct approach: show term-by-term equality using the embedding
  have h_eq_terms : ∀ i : Fin n, Lebesgue_measure (E' i.val) = Lebesgue_measure (E i) := by
    intro i
    simp only [E', dite_eq_left i.isLt]

  -- The tsum over ℕ equals the tsum over Fin n via reindexing
  -- Show that the support of E' is contained in {k : k < n}
  have h_support : Function.support (fun k => Lebesgue_measure (E' k)) ⊆ Set.Iio n := by
    intro k hk
    simp only [Set.mem_Iio]
    contrapose! hk
    simp only [Function.mem_support, not_not]
    exact h_measure_empty k hk
  -- Reindex from ℕ to Set.Iio n
  rw [← tsum_subtype_eq_of_support_subset h_support]
  -- Define equivalence between ↑(Set.Iio n) and Fin n
  let e : ↑(Set.Iio n) ≃ Fin n := {
    toFun := fun ⟨k, hk⟩ => ⟨k, Set.mem_Iio.mp hk⟩
    invFun := fun i => ⟨i.val, Set.mem_Iio.mpr i.isLt⟩
    left_inv := fun ⟨k, hk⟩ => rfl
    right_inv := fun i => rfl
  }
  -- Use the equivalence to reindex the tsum
  rw [← Equiv.tsum_eq e]
  congr 1
  ext ⟨k, hk⟩
  simp only [e, Equiv.coe_fn_mk]
  exact h_eq_terms ⟨k, Set.mem_Iio.mp hk⟩

theorem Lebesgue_measure.union {d:ℕ} {E F: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) (hdisj: E ∩ F = ∅) : Lebesgue_measure (E ∪ F) = Lebesgue_measure E + Lebesgue_measure F := by
  -- Apply finite_union with n=2
  let S : Fin 2 → Set (EuclideanSpace' d) := ![E, F]
  have h_union : E ∪ F = ⋃ n, S n := by
    ext x
    simp only [S, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro h
      cases h with
      | inl hl => exact ⟨0, hl⟩
      | inr hr => exact ⟨1, hr⟩
    · intro ⟨n, hn⟩
      fin_cases n
      · left; exact hn
      · right; exact hn
  have hmes : ∀ n, LebesgueMeasurable (S n) := by intro n; fin_cases n <;> simp [S, hE, hF]
  have hdisj' : Set.univ.PairwiseDisjoint S := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [S, Function.onFun]
      exact Set.disjoint_iff_inter_eq_empty.mpr hdisj
    · simp only [S, Function.onFun]
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm F E ▸ hdisj)
    · exact (hij rfl).elim
  rw [h_union, Lebesgue_measure.finite_union hmes hdisj']
  rw [tsum_fintype]
  simp only [S, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma LebesgueMeasurable.sdiff {d : ℕ} {E F : Set (EuclideanSpace' d)}
    (hE : LebesgueMeasurable E) (hF : LebesgueMeasurable F) : LebesgueMeasurable (E \ F) := by
  rw [Set.sdiff_eq]
  exact LebesgueMeasurable.inter hE hF.complement

private lemma EReal.tsum_eq_coe_ennreal {f : ℕ → EReal} (hf : ∀ n, 0 ≤ f n) :
    ∑' n, f n = ((∑' n, (f n).toENNReal : ENNReal) : EReal) := by
  let φ : ENNReal →+ EReal := {
    toFun := (↑·)
    map_zero' := rfl
    map_add' := EReal.coe_ennreal_add
  }
  have h_coe : ∀ n, f n = ((f n).toENNReal : EReal) := fun n => (EReal.coe_toENNReal (hf n)).symm
  conv_lhs => arg 1; ext n; rw [h_coe n]
  exact (Summable.map_tsum CompleteLattice.summable φ continuous_coe_ennreal_ereal).symm

private lemma EReal.coe_ennreal_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ENNReal) :
    ((∑ i ∈ s, f i : ENNReal) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

private lemma abstract_mono {d : ℕ} (m : Set (EuclideanSpace' d) → EReal)
    (h_empty : m ∅ = 0) (h_pos : ∀ E, 0 ≤ m E)
    (hadd : ∀ E : ℕ → Set (EuclideanSpace' d), (Set.univ.PairwiseDisjoint E) → (∀ n, LebesgueMeasurable (E n)) → m (⋃ n, E n) = ∑' n, m (E n))
    {E F : Set (EuclideanSpace' d)} (hsub : E ⊆ F) (hE : LebesgueMeasurable E) (hF : LebesgueMeasurable F) :
    m E ≤ m F := by
  let S : ℕ → Set (EuclideanSpace' d) := fun n => if n = 0 then E else if n = 1 then F \ E else ∅
  have hS_meas : ∀ n, LebesgueMeasurable (S n) := fun n => by
    dsimp [S]
    split_ifs
    · exact hE
    · exact LebesgueMeasurable.sdiff hF hE
    · exact LebesgueMeasurable.empty
  have hS_disj : Set.univ.PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [S, ite_true, ite_false,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, false_and,
      Set.mem_empty_iff_false] at hxi hxj
    · exact hij rfl
    · exact hxj.2 hxi
    · exact hxi.2 hxj
    · exact hij rfl
  have hS_union : (⋃ n, S n) = F := by
    ext x
    simp only [Set.mem_iUnion, S]
    constructor
    · intro ⟨n, hn⟩
      split_ifs at hn
      · exact hsub hn
      · exact hn.1
      · exact False.elim hn
    · intro hx
      by_cases hxE : x ∈ E
      · exact ⟨0, by simp [hxE]⟩
      · exact ⟨1, by simp [hx, hxE]⟩
  have hmF : m F = ∑' n, m (S n) := by
    rw [← hS_union]
    exact hadd S hS_disj hS_meas
  have h_sum : ∑' n, m (S n) = m E + m (F \ E) := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, S]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [S, h0, h1, h_empty]
  rw [hmF, h_sum]
  calc m E = m E + 0 := (add_zero _).symm
    _ ≤ m E + m (F \ E) := add_le_add_right (h_pos (F \ E)) (m E)

private lemma dyadicCube_subdivide {d : ℕ} {m n : ℕ} (hmn : m ≤ n) (a : Fin d → ℤ) :
    (DyadicCube (m : ℤ) a).toSet =
      ⋃ c : Fin d → Fin (2 ^ (n - m)),
        (DyadicCube (n : ℤ) (fun i => (2 : ℤ) ^ (n - m) * a i + (c i : ℤ))).toSet := by
  ext x
  simp only [Set.mem_iUnion, Box.mem_toSet, DyadicCube, BoundedInterval.set_Icc, Set.mem_Icc]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
  have h2nm_pos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have h_pow_mul : (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (m : ℤ) = (2 : ℝ) ^ (n : ℤ) := by
    rw [← zpow_natCast (2 : ℝ) (n - m), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  constructor
  · intro hx
    have h_coord : ∀ i : Fin d, ∃ c : Fin (2 ^ (n - m)),
        ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c : ℝ)) / (2 : ℝ) ^ (n : ℤ) ≤ x i ∧
          x i ≤ ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c : ℝ) + 1) / (2 : ℝ) ^ (n : ℤ) := by
      intro i
      obtain ⟨hx1, hx2⟩ := hx i
      let y : ℝ := x i * (2 : ℝ) ^ (n : ℤ) - (2 : ℝ) ^ (n - m) * (a i : ℝ)
      have hy_nonneg : 0 ≤ y := by
        have h_mul1 : (a i : ℝ) / (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (n : ℤ) = (2 : ℝ) ^ (n - m) * (a i : ℝ) := by
          rw [← h_pow_mul]
          field_simp
        have h_le : (a i : ℝ) / (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (n : ℤ) ≤ x i * (2 : ℝ) ^ (n : ℤ) :=
          mul_le_mul_of_nonneg_right hx1 (le_of_lt h2n_pos)
        linarith
      have hy_le : y ≤ (2 : ℝ) ^ (n - m) := by
        have h_mul2 : ((a i : ℝ) + 1) / (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (n : ℤ) =
            (2 : ℝ) ^ (n - m) * (a i : ℝ) + (2 : ℝ) ^ (n - m) := by
          rw [← h_pow_mul]
          field_simp
        have h_le : x i * (2 : ℝ) ^ (n : ℤ) ≤ ((a i : ℝ) + 1) / (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (n : ℤ) :=
          mul_le_mul_of_nonneg_right hx2 (le_of_lt h2n_pos)
        linarith
      by_cases hy_eq : y = (2 : ℝ) ^ (n - m)
      · have hK_pos : 0 < 2 ^ (n - m) := Nat.pow_pos (by norm_num)
        refine ⟨⟨2 ^ (n - m) - 1, Nat.sub_lt hK_pos one_pos⟩, ?_⟩
        have h_cast : ((⟨2 ^ (n - m) - 1, Nat.sub_lt hK_pos one_pos⟩ : Fin (2 ^ (n - m))) : ℝ) =
            (2 : ℝ) ^ (n - m) - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow]
          push_cast
          rfl
        rw [h_cast]
        constructor
        · rw [div_le_iff₀ h2n_pos]
          linarith
        · rw [le_div_iff₀ h2n_pos]
          linarith
      · have hy_lt : y < (2 : ℝ) ^ (n - m) := lt_of_le_of_ne hy_le hy_eq
        have h_floor_lt : ⌊y⌋₊ < 2 ^ (n - m) := by
          rw [Nat.floor_lt hy_nonneg]
          simpa using hy_lt
        refine ⟨⟨⌊y⌋₊, h_floor_lt⟩, ?_⟩
        have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_nonneg
        have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        constructor
        · rw [div_le_iff₀ h2n_pos]
          dsimp [y] at h1
          linarith
        · rw [le_div_iff₀ h2n_pos]
          dsimp [y] at h2
          linarith
    choose c hc using h_coord
    refine ⟨c, fun i => ?_⟩
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hc i
  · rintro ⟨c, hc⟩ i
    obtain ⟨hc1, hc2⟩ := hc i
    have hc_nonneg : (0 : ℝ) ≤ (c i : ℝ) := Nat.cast_nonneg _
    have hc_le : (c i : ℝ) + 1 ≤ (2 : ℝ) ^ (n - m) := by
      have : (c i : ℕ) + 1 ≤ 2 ^ (n - m) := (c i).isLt
      exact_mod_cast this
    have h_left : (a i : ℝ) / (2 : ℝ) ^ (m : ℤ) ≤
        ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c i : ℝ)) / (2 : ℝ) ^ (n : ℤ) := by
      rw [div_le_div_iff₀ h2m_pos h2n_pos, ← h_pow_mul]
      nlinarith
    have h_right : ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c i : ℝ) + 1) / (2 : ℝ) ^ (n : ℤ) ≤
        ((a i : ℝ) + 1) / (2 : ℝ) ^ (m : ℤ) := by
      rw [div_le_div_iff₀ h2n_pos h2m_pos, ← h_pow_mul]
      nlinarith
    have hc1' : ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c i : ℝ)) / (2 : ℝ) ^ (n : ℤ) ≤ x i := by
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hc1
    have hc2' : x i ≤ ((2 : ℝ) ^ (n - m) * (a i : ℝ) + (c i : ℝ) + 1) / (2 : ℝ) ^ (n : ℤ) := by
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hc2
    exact ⟨le_trans h_left hc1', le_trans hc2' h_right⟩

/-- Exercise 1.2.11(a) (Upward monotone convergence). -/
theorem Lebesgue_measure.upward_monotone_convergence {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)) (hmono: ∀ n, E n ⊆ E (n + 1)) : Filter.atTop.Tendsto (fun n ↦ Lebesgue_measure (E n)) (nhds (Lebesgue_measure (⋃ n, E n))) := by
  -- [Exercise solution]
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → E a ⊆ E b := fun {a b} hab => monotone_nat_of_le_succ hmono hab
  let F : ℕ → Set (EuclideanSpace' d) := fun n =>
    match n with
    | 0 => E 0
    | k + 1 => E (k + 1) \ E k
  have hF_meas : ∀ n, LebesgueMeasurable (F n) := by
    intro n
    cases n with
    | zero => exact hE 0
    | succ k => exact LebesgueMeasurable.sdiff (hE (k + 1)) (hE k)
  have hF_disj : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · cases j with
      | zero => omega
      | succ k =>
        have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
        have hx_Ei : x ∈ E i := by
          cases i with
          | zero => exact hxi
          | succ m => exact hxi.1
        exact hxj.2 (hmono_le hik hx_Ei)
    · exact hij rfl
    · cases i with
      | zero => omega
      | succ k =>
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hgt
        have hx_Ej : x ∈ E j := by
          cases j with
          | zero => exact hxj
          | succ m => exact hxj.1
        exact hxi.2 (hmono_le hjk hx_Ej)
  have hF_union_n : ∀ n : ℕ, (⋃ k : Fin (n + 1), F k.val) = E n := by
    intro n
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro ⟨⟨k, hk⟩, hxk⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      cases k with
      | zero => exact hmono_le hkn hxk
      | succ m => exact hmono_le hkn hxk.1
    · intro hxn
      have hex : ∃ k ≤ n, x ∈ E k := ⟨n, le_refl n, hxn⟩
      classical
      let k₀ := Nat.find hex
      have hk₀ : k₀ ≤ n ∧ x ∈ E k₀ := Nat.find_spec hex
      refine ⟨⟨k₀, Nat.lt_succ_of_le hk₀.1⟩, ?_⟩
      by_cases h0 : k₀ = 0
      · simp only [h0, F]
        exact h0 ▸ hk₀.2
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hm_not : ¬ x ∈ E m := by
          intro hxm
          have h_lt : m < k₀ := by omega
          exact Nat.find_min hex h_lt ⟨le_trans (Nat.le_of_lt h_lt) hk₀.1, hxm⟩
        simp only [hm, F, Set.mem_sdiff]
        exact ⟨by rw [← show k₀ = m + 1 from hm]; exact hk₀.2, hm_not⟩
  have hF_union : (⋃ n, F n) = ⋃ n, E n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, hn⟩
      | succ k => exact ⟨k + 1, hn.1⟩
    · intro ⟨n, hn⟩
      have hx_fin : x ∈ ⋃ k : Fin (n + 1), F k.val := (hF_union_n n).symm ▸ hn
      obtain ⟨⟨k, _⟩, hxk⟩ := Set.mem_iUnion.mp hx_fin
      exact ⟨k, hxk⟩
  have h_meas_n : ∀ n : ℕ, Lebesgue_measure (E n) = ∑ k ∈ Finset.range (n + 1), Lebesgue_measure (F k) := by
    intro n
    rw [← hF_union_n n]
    have hF_disj' : Set.univ.PairwiseDisjoint (fun k : Fin (n + 1) => F k.val) := by
      intro i _ j _ hij
      exact hF_disj (Set.mem_univ _) (Set.mem_univ _) (fun h => hij (Fin.ext h))
    rw [Lebesgue_measure.finite_union (fun k => hF_meas k.val) hF_disj', tsum_fintype]
    rw [← Fin.sum_univ_eq_sum_range (fun k => Lebesgue_measure (F k))]
  have h_meas_union : Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (F n) := by
    rw [← hF_union]
    exact Lebesgue_measure.countable_union hF_meas hF_disj
  let g : ℕ → ENNReal := fun k => (Lebesgue_measure (F k)).toENNReal
  have hg_coe : ∀ k, Lebesgue_measure (F k) = (g k : EReal) :=
    fun k => (EReal.coe_toENNReal (Lebesgue_outer_measure.nonneg _)).symm
  have h_enn_tendsto : Filter.atTop.Tendsto (fun N => ∑ k ∈ Finset.range N, g k) (nhds (∑' k, g k)) :=
    ENNReal.tendsto_nat_tsum g
  have h_shift : Filter.atTop.Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), g k) (nhds (∑' k, g k)) :=
    h_enn_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have h_ereal_tendsto : Filter.atTop.Tendsto
      (fun n => ((∑ k ∈ Finset.range (n + 1), g k : ENNReal) : EReal))
      (nhds ((∑' k, g k : ENNReal) : EReal)) :=
    continuous_coe_ennreal_ereal.continuousAt.tendsto.comp h_shift
  have h_eq_fn : (fun n => ((∑ k ∈ Finset.range (n + 1), g k : ENNReal) : EReal)) =
      (fun n => Lebesgue_measure (E n)) := by
    ext n
    rw [EReal.coe_ennreal_finset_sum']
    simp_rw [← hg_coe]
    exact (h_meas_n n).symm
  have h_eq_lim : ((∑' k, g k : ENNReal) : EReal) = Lebesgue_measure (⋃ n, E n) := by
    rw [h_meas_union]
    exact (EReal.tsum_eq_coe_ennreal (fun k => Lebesgue_outer_measure.nonneg _)).symm
  rw [h_eq_fn, h_eq_lim] at h_ereal_tendsto
  exact h_ereal_tendsto

/-- Exercise 1.2.11(b) (Downward monotone convergence). -/
theorem Lebesgue_measure.downward_monotone_convergence {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)) (hmono: ∀ n, E (n+1) ⊆ E n) (hfin: ∃ n, Lebesgue_measure (E n) < ⊤) : Filter.atTop.Tendsto (fun n ↦ Lebesgue_measure (E n)) (nhds (Lebesgue_measure (⋂ n, E n))) := by
  -- [Exercise solution]
  obtain ⟨n₀, hn₀⟩ := hfin
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → E b ⊆ E a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hmono _) ih
  rw [← Filter.tendsto_add_atTop_iff_nat n₀]
  have h_inter_shift : (⋂ n, E n) = ⋂ n, E (n + n₀) := by
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro h n; exact h (n + n₀)
    · intro h n
      by_cases hn : n ≤ n₀
      · exact hmono_le hn (by simpa using h 0)
      · have h1 : n₀ ≤ n := le_of_not_ge hn
        have : n = (n - n₀) + n₀ := by omega
        rw [this]
        exact h (n - n₀)
  rw [h_inter_shift]
  let F : ℕ → Set (EuclideanSpace' d) := fun n => E n₀ \ E (n + n₀)
  have hF_meas : ∀ n, LebesgueMeasurable (F n) := fun n => LebesgueMeasurable.sdiff (hE n₀) (hE (n + n₀))
  have hF_mono : ∀ n, F n ⊆ F (n + 1) := by
    intro n x ⟨hx0, hxn⟩
    refine ⟨hx0, fun h => hxn ?_⟩
    rw [show n + 1 + n₀ = (n + n₀) + 1 by omega] at h
    exact hmono (n + n₀) h
  have hF_union : (⋃ n, F n) = E n₀ \ ⋂ n, E (n + n₀) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_iInter, F]
    constructor
    · rintro ⟨n, hx0, hxn⟩
      exact ⟨hx0, fun h => hxn (h n)⟩
    · rintro ⟨hx0, hx_not⟩
      push Not at hx_not
      obtain ⟨n, hn⟩ := hx_not
      exact ⟨n, hx0, hn⟩
  have h_up := Lebesgue_measure.upward_monotone_convergence hF_meas hF_mono
  rw [hF_union] at h_up
  have h_sub : ∀ n, E (n + n₀) ⊆ E n₀ := fun n => hmono_le (Nat.le_add_left n₀ n)
  have h_inter_sub : (⋂ n, E (n + n₀)) ⊆ E n₀ := fun x hx => by simpa using Set.mem_iInter.mp hx 0
  have h_add_n : ∀ n, Lebesgue_measure (E n₀) = Lebesgue_measure (E (n + n₀)) + Lebesgue_measure (F n) := by
    intro n
    have h_eq : E n₀ = E (n + n₀) ∪ F n := (Set.union_sdiff_cancel (h_sub n)).symm
    have h_disj : E (n + n₀) ∩ F n = ∅ := by
      ext x; simp [F]
    conv_lhs => rw [h_eq]
    exact Lebesgue_measure.union (hE (n + n₀)) (hF_meas n) h_disj
  have h_add_inter : Lebesgue_measure (E n₀) =
      Lebesgue_measure (⋂ n, E (n + n₀)) + Lebesgue_measure (E n₀ \ ⋂ n, E (n + n₀)) := by
    have h_eq : E n₀ = (⋂ n, E (n + n₀)) ∪ (E n₀ \ ⋂ n, E (n + n₀)) :=
      (Set.union_sdiff_cancel h_inter_sub).symm
    have h_disj : (⋂ n, E (n + n₀)) ∩ (E n₀ \ ⋂ n, E (n + n₀)) = ∅ := by
      ext x; simp
    conv_lhs => rw [h_eq]
    exact Lebesgue_measure.union (LebesgueMeasurable.countable_inter (fun n => hE (n + n₀)))
      (LebesgueMeasurable.sdiff (hE n₀) (LebesgueMeasurable.countable_inter (fun n => hE (n + n₀)))) h_disj
  have h_real_up : Filter.atTop.Tendsto (fun n => (Lebesgue_measure (F n)).toReal)
      (nhds (Lebesgue_measure (E n₀ \ ⋂ n, E (n + n₀))).toReal) :=
    (EReal.tendsto_toReal (ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono Set.sdiff_subset))
      (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))).comp h_up
  have h_real_sub : Filter.atTop.Tendsto
      (fun n => (Lebesgue_measure (E n₀)).toReal - (Lebesgue_measure (F n)).toReal)
      (nhds ((Lebesgue_measure (E n₀)).toReal - (Lebesgue_measure (E n₀ \ ⋂ n, E (n + n₀))).toReal)) :=
    tendsto_const_nhds.sub h_real_up
  have h_toReal_n : ∀ n, (Lebesgue_measure (E (n + n₀))).toReal =
      (Lebesgue_measure (E n₀)).toReal - (Lebesgue_measure (F n)).toReal := by
    intro n
    have h1 : Lebesgue_measure (E (n + n₀)) ≠ ⊤ :=
      ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono (h_sub n))
    have h2 : Lebesgue_measure (F n) ≠ ⊤ :=
      ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono Set.sdiff_subset)
    have h_eq := congrArg EReal.toReal (h_add_n n)
    rw [EReal.toReal_add h1 (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))
      h2 (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))] at h_eq
    linarith
  have h_toReal_inter : (Lebesgue_measure (⋂ n, E (n + n₀))).toReal =
      (Lebesgue_measure (E n₀)).toReal - (Lebesgue_measure (E n₀ \ ⋂ n, E (n + n₀))).toReal := by
    have h1 : Lebesgue_measure (⋂ n, E (n + n₀)) ≠ ⊤ :=
      ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono h_inter_sub)
    have h2 : Lebesgue_measure (E n₀ \ ⋂ n, E (n + n₀)) ≠ ⊤ :=
      ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono Set.sdiff_subset)
    have h_eq := congrArg EReal.toReal h_add_inter
    rw [EReal.toReal_add h1 (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))
      h2 (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))] at h_eq
    linarith
  simp_rw [← h_toReal_n, ← h_toReal_inter] at h_real_sub
  have h_ereal := continuous_coe_real_ereal.continuousAt.tendsto.comp h_real_sub
  have h_coe_n : (fun n => ((Lebesgue_measure (E (n + n₀))).toReal : EReal)) = fun n => Lebesgue_measure (E (n + n₀)) := by
    ext n
    exact EReal.coe_toReal (ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono (h_sub n)))
      (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))
  have h_coe_inter : ((Lebesgue_measure (⋂ n, E (n + n₀))).toReal : EReal) = Lebesgue_measure (⋂ n, E (n + n₀)) :=
    EReal.coe_toReal (ne_top_of_le_ne_top hn₀.ne (Lebesgue_outer_measure.mono h_inter_sub))
      (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))
  simp only [Function.comp_def, h_coe_n, h_coe_inter] at h_ereal
  exact h_ereal

/-- Exercise 1.2.11 (c) (counterexample). -/
example : ∃ (d:ℕ) (E: ℕ → Set (EuclideanSpace' d)) (hE: ∀ n, LebesgueMeasurable (E n)) (hmono: ∀ n, E (n+1) ⊆ E n), ¬ Filter.atTop.Tendsto (fun n ↦ Lebesgue_measure (E n)) (nhds (Lebesgue_measure (⋂ n, E n))) := by
  -- [Exercise solution]
  let E : ℕ → Set (EuclideanSpace' 1) := fun n => Real.equiv_EuclideanSpace' '' Set.Ici (n : ℝ)
  have hE_meas : ∀ n, LebesgueMeasurable (E n) := by
    intro n
    have h_eq : E n = { x : EuclideanSpace' 1 | (n : ℝ) ≤ x 0 } := by
      ext x
      simp only [E, Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, rfl⟩
        simpa using hr
      · intro hx
        refine ⟨x 0, hx, ?_⟩
        apply PiLp.ext
        intro i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rfl
    rw [h_eq]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)).measurable
  have hmono : ∀ n, E (n + 1) ⊆ E n := by
    intro n x ⟨r, hr, hrx⟩
    refine ⟨r, ?_, hrx⟩
    simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one] at hr ⊢
    linarith
  refine ⟨1, E, hE_meas, hmono, ?_⟩
  have h_inter : (⋂ n, E n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E, Set.mem_image,
      Set.mem_Ici]
    obtain ⟨n, hn⟩ := exists_nat_gt (x 0)
    refine ⟨n, ?_⟩
    rintro ⟨r, hr, rfl⟩
    simp at hr hn
    linarith
  have h_meas_top : ∀ n, Lebesgue_measure (E n) = ⊤ := by
    intro n
    rw [eq_top_iff]
    have h_ge_nat : ∀ k : ℕ, (k : EReal) ≤ Lebesgue_measure (E n) := by
      intro k
      let B : Box 1 := BoundedInterval.Icc (n : ℝ) ((n : ℝ) + (k : ℝ))
      have h_sub : B.toSet ⊆ E n := by
        intro x hx
        rw [BoundedInterval.coe_of_box] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        refine ⟨r, ?_, rfl⟩
        exact hr.1
      have hB_meas : Lebesgue_measure B.toSet = (k : EReal) := by
        unfold Lebesgue_measure
        rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box]
        simp only [B, Box.volume_of_interval, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [show (n : ℝ) + (k : ℝ) - (n : ℝ) = (k : ℝ) by ring, max_eq_left (Nat.cast_nonneg k)]
        norm_cast
      calc (k : EReal) = Lebesgue_measure B.toSet := hB_meas.symm
        _ ≤ Lebesgue_measure (E n) := Lebesgue_outer_measure.mono h_sub
    by_contra h_lt
    push Not at h_lt
    have h_ne_top : Lebesgue_measure (E n) ≠ ⊤ := ne_of_lt h_lt
    have h_ne_bot : Lebesgue_measure (E n) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    obtain ⟨k, hk⟩ := exists_nat_gt (Lebesgue_measure (E n)).toReal
    have h_le := h_ge_nat k
    rw [← EReal.coe_toReal h_ne_top h_ne_bot] at h_le
    have hk' : (k : ℝ) ≤ (Lebesgue_measure (E n)).toReal := EReal.coe_le_coe_iff.mp (by simpa using h_le)
    linarith
  intro h_tendsto
  simp_rw [h_meas_top] at h_tendsto
  rw [h_inter, Lebesgue_measure.empty] at h_tendsto
  have h_eq : (⊤ : EReal) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (⊤ : EReal))) h_tendsto
  exact absurd h_eq EReal.top_ne_zero

/-- Exercise 1.2.12(i) (Monotonicity) -/
example {d:ℕ} (m: Set (EuclideanSpace' d) → EReal) (h_empty: m ∅ = 0) (h_pos: ∀ E, 0 ≤ m E) (hadd: ∀ E: ℕ → Set (EuclideanSpace' d), (Set.univ.PairwiseDisjoint E) → (∀ n, LebesgueMeasurable (E n)) → m (⋃ n, E n) = ∑' n, m (E n)) {E F: Set (EuclideanSpace' d)}
(hsub: E ⊆ F) (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) : m E ≤ m F := by
  -- [Exercise solution]
  exact abstract_mono m h_empty h_pos hadd hsub hE hF

/-- Exercise 1.2.12(ii) (σ-subadditivity) -/
example {d:ℕ} (m: Set (EuclideanSpace' d) → EReal) (h_empty: m ∅ = 0) (h_pos: ∀ E, 0 ≤ m E) (hadd: ∀ E: ℕ → Set (EuclideanSpace' d), (Set.univ.PairwiseDisjoint E) → (∀ n, LebesgueMeasurable (E n)) → m (⋃ n, E n) = ∑' n, m (E n)) {E: ℕ → Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)):  m (⋃ n, E n) ≤ ∑' n, m (E n) := by
  -- [Exercise solution]
  let F : ℕ → Set (EuclideanSpace' d) := fun n => E n \ ⋃ k ∈ Finset.range n, E k
  have hF_meas : ∀ n, LebesgueMeasurable (F n) := fun n =>
    LebesgueMeasurable.sdiff (hE n) (LebesgueMeasurable.finset_union (fun k _ => hE k))
  have hF_disj : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt, hxi.1⟩⟩)
    · exact hij rfl
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hgt, hxj.1⟩⟩)
  have hF_union : (⋃ n, F n) = ⋃ n, E n := by
    ext x
    simp only [Set.mem_iUnion, F]
    constructor
    · rintro ⟨n, hxn, _⟩; exact ⟨n, hxn⟩
    · intro hx
      classical
      let n := Nat.find hx
      have hn : x ∈ E n := Nat.find_spec hx
      refine ⟨n, hn, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hF_union, hadd F hF_disj hF_meas]
  have h_mono : ∀ n, m (F n) ≤ m (E n) := fun n =>
    abstract_mono m h_empty h_pos hadd Set.sdiff_subset (hF_meas n) (hE n)
  rw [EReal.tsum_eq_coe_ennreal (fun n => h_pos (F n)),
      EReal.tsum_eq_coe_ennreal (fun n => h_pos (E n))]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  apply tsum_le_tsum
  intro n
  have h1 : m (F n) = ((m (F n)).toENNReal : EReal) := (EReal.coe_toENNReal (h_pos (F n))).symm
  have h2 : m (E n) = ((m (E n)).toENNReal : EReal) := (EReal.coe_toENNReal (h_pos (E n))).symm
  have hmn := h_mono n
  rw [h1, h2] at hmn
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hmn

/-- Exercise 1.2.13(i) -/
example {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} {E₀: Set (EuclideanSpace' d)} (hE: ∀ n, LebesgueMeasurable (E n)) (hpoint: ∀ x, Filter.atTop.Tendsto (fun n ↦ (E n).indicator' x) (nhds (E₀.indicator' x))) : LebesgueMeasurable E₀ := by
  -- [Exercise solution]
  have h_eq : E₀ = ⋃ N : ℕ, ⋂ k : ℕ, E (N + k) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      have h_lim := hpoint x
      rw [Set.indicator'_of_mem hx, Metric.tendsto_atTop] at h_lim
      obtain ⟨N, hN⟩ := h_lim (1 / 2) (by norm_num)
      refine ⟨N, fun k => ?_⟩
      have h_dist := hN (N + k) (Nat.le_add_right N k)
      by_contra h_not
      rw [Set.indicator'_of_notMem h_not, Real.dist_eq] at h_dist
      norm_num at h_dist
    · rintro ⟨N, hN⟩
      have h_const : Filter.atTop.Tendsto (fun n => (E n).indicator' x) (nhds 1) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_comm k N]
        exact (Set.indicator'_of_mem (hN k)).symm
      have h_one : E₀.indicator' x = 1 := tendsto_nhds_unique (hpoint x) h_const
      by_contra hx
      rw [Set.indicator'_of_notMem hx] at h_one
      norm_num at h_one
  rw [h_eq]
  apply LebesgueMeasurable.countable_union
  intro N
  apply LebesgueMeasurable.countable_inter
  intro k
  exact hE (N + k)

/-- Exercise 1.2.13(ii) -/
example {d:ℕ} {E: ℕ → Set (EuclideanSpace' d)} {E₀ F: Set (EuclideanSpace' d)}
  (hE: ∀ n, LebesgueMeasurable (E n))
  (hpoint: ∀ x, Filter.atTop.Tendsto (fun n ↦ (E n).indicator' x) (nhds (E₀.indicator' x)))
  (hsub: ∀ n, E n ⊆ F) (hFmes: LebesgueMeasurable F) (hfin: Lebesgue_measure F < ⊤) : Filter.atTop.Tendsto (fun n ↦ Lebesgue_measure (E n)) (nhds (Lebesgue_measure E₀)) := by
  -- [Exercise solution]
  let G : ℕ → Set (EuclideanSpace' d) := fun N => ⋂ k : ℕ, E (N + k)
  let H : ℕ → Set (EuclideanSpace' d) := fun N => ⋃ k : ℕ, E (N + k)
  have hG_meas : ∀ N, LebesgueMeasurable (G N) := fun N =>
    LebesgueMeasurable.countable_inter (fun k => hE (N + k))
  have hH_meas : ∀ N, LebesgueMeasurable (H N) := fun N =>
    LebesgueMeasurable.countable_union (fun k => hE (N + k))
  have hG_mono : ∀ N, G N ⊆ G (N + 1) := by
    intro N x hx
    simp only [G, Set.mem_iInter] at hx ⊢
    intro k
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hx (k + 1)
  have hH_mono : ∀ N, H (N + 1) ⊆ H N := by
    intro N x hx
    simp only [H, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + 1, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk⟩
  have hG_union : (⋃ N, G N) = E₀ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter, G]
    constructor
    · rintro ⟨N, hN⟩
      have h_const : Filter.atTop.Tendsto (fun n => (E n).indicator' x) (nhds 1) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_comm k N]
        exact (Set.indicator'_of_mem (hN k)).symm
      have h_one : E₀.indicator' x = 1 := tendsto_nhds_unique (hpoint x) h_const
      by_contra hx
      rw [Set.indicator'_of_notMem hx] at h_one
      norm_num at h_one
    · intro hx
      have h_lim := hpoint x
      rw [Set.indicator'_of_mem hx, Metric.tendsto_atTop] at h_lim
      obtain ⟨N, hN⟩ := h_lim (1 / 2) (by norm_num)
      refine ⟨N, fun k => ?_⟩
      have h_dist := hN (N + k) (Nat.le_add_right N k)
      by_contra h_not
      rw [Set.indicator'_of_notMem h_not, Real.dist_eq] at h_dist
      norm_num at h_dist
  have hH_inter : (⋂ N, H N) = E₀ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_iUnion, H]
    constructor
    · intro hx
      by_contra hx0
      have h_lim := hpoint x
      rw [Set.indicator'_of_notMem hx0, Metric.tendsto_atTop] at h_lim
      obtain ⟨N, hN⟩ := h_lim (1 / 2) (by norm_num)
      obtain ⟨k, hk⟩ := hx N
      have h_dist := hN (N + k) (Nat.le_add_right N k)
      rw [Set.indicator'_of_mem hk, Real.dist_eq] at h_dist
      norm_num at h_dist
    · intro hx N
      have h_lim := hpoint x
      rw [Set.indicator'_of_mem hx, Metric.tendsto_atTop] at h_lim
      obtain ⟨M, hM⟩ := h_lim (1 / 2) (by norm_num)
      have h_dist := hM (N + M) (Nat.le_add_left M N)
      by_contra h_not
      have hNM_not : x ∉ E (N + M) := fun h => h_not ⟨M, h⟩
      rw [Set.indicator'_of_notMem hNM_not, Real.dist_eq] at h_dist
      norm_num at h_dist
  have hG_tendsto : Filter.atTop.Tendsto (fun N => Lebesgue_measure (G N)) (nhds (Lebesgue_measure E₀)) := by
    rw [← hG_union]
    exact Lebesgue_measure.upward_monotone_convergence hG_meas hG_mono
  have hH_fin : ∃ N, Lebesgue_measure (H N) < ⊤ := by
    refine ⟨0, lt_of_le_of_lt (Lebesgue_outer_measure.mono ?_) hfin⟩
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact hsub _ hk
  have hH_tendsto : Filter.atTop.Tendsto (fun N => Lebesgue_measure (H N)) (nhds (Lebesgue_measure E₀)) := by
    rw [← hH_inter]
    exact Lebesgue_measure.downward_monotone_convergence hH_meas hH_mono hH_fin
  have h_le_1 : ∀ N, Lebesgue_measure (G N) ≤ Lebesgue_measure (E N) := fun N =>
    Lebesgue_outer_measure.mono (fun x hx => by simpa [G] using Set.mem_iInter.mp hx 0)
  have h_le_2 : ∀ N, Lebesgue_measure (E N) ≤ Lebesgue_measure (H N) := fun N =>
    Lebesgue_outer_measure.mono (fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hG_tendsto hH_tendsto h_le_1 h_le_2

/-- Exercise 1.2.13(iii) -/
example : ∃ (d:ℕ) (E: ℕ → Set (EuclideanSpace' d)) (E₀ F: Set (EuclideanSpace' d))
  (hE: ∀ n, LebesgueMeasurable (E n))
  (hpoint: ∀ x, Filter.atTop.Tendsto (fun n ↦ (E n).indicator' x) (nhds (E₀.indicator' x)))
  (hsub: ∀ n, E n ⊆ F) (hFmes: LebesgueMeasurable F), ¬ Filter.atTop.Tendsto (fun n ↦ Lebesgue_measure (E n)) (nhds (Lebesgue_measure E₀)) := by
  -- [Exercise solution]
  let B : ℕ → Box 1 := fun n => BoundedInterval.Ico (n : ℝ) ((n : ℝ) + 1)
  let E : ℕ → Set (EuclideanSpace' 1) := fun n => (B n).toSet
  refine ⟨1, E, ∅, Set.univ, fun n => Box.measurable (B n), ?_, fun _ => Set.subset_univ _,
    isOpen_univ.measurable, ?_⟩
  · intro x
    rw [Set.indicator'_of_notMem (Set.notMem_empty x)]
    obtain ⟨N, hN⟩ := exists_nat_gt (x 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hx_not : x ∉ E n := by
      intro hx
      have hx0 := hx 0
      simp only [B, BoundedInterval.set_Ico, Set.mem_Ico] at hx0
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (Set.indicator'_of_notMem hx_not).symm
  · have h_meas : ∀ n, Lebesgue_measure (E n) = 1 := by
      intro n
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box (B n)), IsElementary.measure_of_box]
      simp only [B, Box.volume_of_interval, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
      norm_num
    intro h_tendsto
    simp_rw [h_meas, Lebesgue_measure.empty] at h_tendsto
    have h_eq : (1 : EReal) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : EReal))) h_tendsto
    norm_num at h_eq

/-- Exercise 1.2.14 -/
example {d:ℕ} (E: Set (EuclideanSpace' d)) : ∃ (F: Set (EuclideanSpace' d)), E ⊆ F ∧ LebesgueMeasurable F ∧ Lebesgue_measure F = Lebesgue_outer_measure E := by
  -- [Exercise solution]
  by_cases h_top : Lebesgue_outer_measure E = ⊤
  · refine ⟨Set.univ, Set.subset_univ E, isOpen_univ.measurable, ?_⟩
    unfold Lebesgue_measure
    apply le_antisymm
    · rw [h_top]; exact le_top
    · exact Lebesgue_outer_measure.mono (Set.subset_univ E)
  · have h_eps_pos : ∀ n : ℕ, (0 : EReal) < (1 / ((n : ℝ) + 1) : ℝ) :=
      fun n => EReal.coe_pos.mpr (by positivity)
    choose U hU_open hEU hU_le using fun n =>
      Lebesgue_outer_measure.exists_open_superset_measure_le E _ (h_eps_pos n)
    let F := ⋂ n : ℕ, U n
    refine ⟨F, Set.subset_iInter hEU, LebesgueMeasurable.countable_inter (fun n => (hU_open n).measurable), ?_⟩
    apply le_antisymm
    · apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have h_inv : 1 / ((n : ℝ) + 1) ≤ ε := by
        have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
        exact (one_div_le (by positivity) hε).mpr (le_of_lt h1)
      calc Lebesgue_measure F
          ≤ Lebesgue_outer_measure (U n) := Lebesgue_outer_measure.mono (Set.iInter_subset U n)
        _ ≤ Lebesgue_outer_measure E + (1 / ((n : ℝ) + 1) : ℝ) := hU_le n
        _ ≤ Lebesgue_outer_measure E + (ε : EReal) :=
            add_le_add_right (EReal.coe_le_coe_iff.mpr h_inv) _
    · exact Lebesgue_outer_measure.mono (Set.subset_iInter hEU)

/-- Exercise 1.2.15 (Inner regularity). -/
theorem Lebesgue_measure.eq {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E): Lebesgue_measure E = sSup { M | ∃ K, K ⊆ E ∧ IsCompact K ∧ M = Lebesgue_measure K} := by
  -- [Exercise solution]
  let S := { M : EReal | ∃ K, K ⊆ E ∧ IsCompact K ∧ M = Lebesgue_measure K }
  apply le_antisymm _ (sSup_le (by rintro M ⟨K, hKE, _, rfl⟩; exact Lebesgue_outer_measure.mono hKE))
  let E_n : ℕ → Set (EuclideanSpace' d) := fun n => E ∩ Metric.closedBall 0 n
  have hEn_meas : ∀ n, LebesgueMeasurable (E_n n) := fun n =>
    LebesgueMeasurable.inter hE (LebesgueMeasurable.closedBall 0 n)
  have hEn_mono : ∀ n, E_n n ⊆ E_n (n + 1) := by
    intro n x ⟨hxE, hxb⟩
    refine ⟨hxE, ?_⟩
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.le_succ n) hxb
  have hEn_union : (⋃ n, E_n n) = E := Metric.iUnion_inter_closedBall_nat E 0
  have h_tendsto : Filter.atTop.Tendsto (fun n => Lebesgue_measure (E_n n)) (nhds (Lebesgue_measure E)) := by
    simpa [hEn_union] using Lebesgue_measure.upward_monotone_convergence hEn_meas hEn_mono
  have h_le_sSup : ∀ n, Lebesgue_measure (E_n n) ≤ sSup S := by
    intro n
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    have h_tfae := (LebesgueMeasurable.TFAE (E_n n)).out 1 4
    obtain ⟨K, hK_closed, hKE_n, hK_diff⟩ := h_tfae.mp (hEn_meas n) (ε : EReal) (EReal.coe_pos.mpr hε)
    have hK_bdd : Bornology.IsBounded K :=
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace' d)) (r := (n : ℝ))).subset
        (hKE_n.trans Set.inter_subset_right)
    have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hK_mem : Lebesgue_measure K ∈ S := ⟨K, hKE_n.trans Set.inter_subset_left, hK_compact, rfl⟩
    have h_eq : E_n n = K ∪ (E_n n \ K) := (Set.union_sdiff_cancel hKE_n).symm
    calc Lebesgue_measure (E_n n)
        = Lebesgue_measure (K ∪ (E_n n \ K)) := by conv_lhs => rw [h_eq]
      _ ≤ Lebesgue_measure K + Lebesgue_measure (E_n n \ K) :=
          Lebesgue_outer_measure.union_le_add K (E_n n \ K)
      _ ≤ sSup S + (ε : EReal) := add_le_add (le_sSup hK_mem) hK_diff
  exact isClosed_Iic.mem_of_tendsto h_tendsto (Filter.Eventually.of_forall h_le_sSup)

/-- Exercise 1.2.16 (Criteria for finite measure). -/
theorem LebesgueMeasurable.finite_TFAE {d:ℕ} (E: Set (EuclideanSpace' d)) :
    [
      LebesgueMeasurable E ∧ Lebesgue_measure E < ⊤,
      (∀ ε > 0, ∃ U : Set (EuclideanSpace' d), IsOpen U ∧ E ⊆ U ∧ Lebesgue_measure U < ⊤ ∧ Lebesgue_outer_measure (U \ E) ≤ ε),
      (∀ ε > 0, ∃ U : Set (EuclideanSpace' d), IsOpen U ∧ Bornology.IsBounded U ∧ Lebesgue_outer_measure (symmDiff U E) ≤ ε),
      (∀ ε > 0, ∃ F: Set (EuclideanSpace' d), IsCompact F ∧ F ⊆ E ∧ Lebesgue_outer_measure (E \ F) ≤ ε),
      (∀ ε > 0, ∃ F: Set (EuclideanSpace' d), IsCompact F ∧ Lebesgue_outer_measure (symmDiff F E) ≤ ε),
      (∀ ε > 0, ∃ E': Set (EuclideanSpace' d), LebesgueMeasurable E' ∧ Lebesgue_measure E' < ⊤ ∧ Lebesgue_outer_measure (symmDiff E' E) ≤ ε),
      (∀ ε > 0, ∃ E': Set (EuclideanSpace' d), LebesgueMeasurable E' ∧ Bornology.IsBounded E' ∧ Lebesgue_outer_measure (symmDiff E' E) ≤ ε),
      (∀ ε > 0, ∃ E': Set (EuclideanSpace' d), IsElementary E' ∧ Lebesgue_outer_measure (symmDiff E' E) ≤ ε),
      (∀ ε > 0, ∃ (n:ℤ) (F: Finset (Box d)), (∀ B ∈ F, B.IsDyadicAtScale n) ∧ Lebesgue_outer_measure (symmDiff (⋃ B ∈ F, B.toSet) E) ≤ ε)
    ].TFAE
  := by
  -- [Exercise solution]
  tfae_have 1 → 2 := by
    rintro ⟨hE_meas, hE_fin⟩ ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    obtain ⟨U, hU_open, hEU, hU_diff⟩ := hE_meas (ε' : EReal) (EReal.coe_pos.mpr hε'_pos)
    refine ⟨U, hU_open, hEU, ?_, hU_diff.trans hε'_le⟩
    have hU_eq : U = E ∪ (U \ E) := (Set.union_sdiff_cancel hEU).symm
    calc Lebesgue_measure U
        = Lebesgue_measure (E ∪ (U \ E)) := by conv_lhs => rw [hU_eq]
      _ ≤ Lebesgue_measure E + Lebesgue_measure (U \ E) := Lebesgue_outer_measure.union_le_add E (U \ E)
      _ ≤ Lebesgue_measure E + (ε' : EReal) := add_le_add_right hU_diff _
      _ < ⊤ := EReal.add_lt_top hE_fin.ne (EReal.coe_ne_top ε')
  tfae_have 2 → 6 := by
    intro h ε hε
    obtain ⟨U, hU_open, hEU, hU_fin, hU_diff⟩ := h ε hε
    refine ⟨U, hU_open.measurable, hU_fin, ?_⟩
    have h_symm : symmDiff U E = U \ E := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
    rw [h_symm]
    exact hU_diff
  tfae_have 6 → 1 := by
    intro h
    constructor
    · exact ((LebesgueMeasurable.TFAE E).out 1 6).mpr (fun ε hε => by
        obtain ⟨E', hE'_meas, _, h_symm⟩ := h ε hε
        exact ⟨E', hE'_meas, h_symm⟩)
    · obtain ⟨E', _, hE'_fin, h_symm⟩ := h 1 (by norm_num)
      have h_sub : E ⊆ E' ∪ symmDiff E' E := by
        intro x hx
        by_cases hxE' : x ∈ E'
        · exact Or.inl hxE'
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx, hxE'⟩))
      calc Lebesgue_measure E
          ≤ Lebesgue_measure (E' ∪ symmDiff E' E) := Lebesgue_outer_measure.mono h_sub
        _ ≤ Lebesgue_measure E' + Lebesgue_outer_measure (symmDiff E' E) :=
            Lebesgue_outer_measure.union_le_add _ _
        _ ≤ Lebesgue_measure E' + 1 := add_le_add_right h_symm _
        _ < ⊤ := EReal.add_lt_top hE'_fin.ne (EReal.coe_ne_top 1)
  tfae_have 1 → 4 := by
    rintro ⟨hE_meas, hE_fin⟩ ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    by_cases hE_zero : Lebesgue_measure E = 0
    · refine ⟨∅, isCompact_empty, Set.empty_subset E, ?_⟩
      rw [Set.sdiff_empty]
      exact hE_zero.le.trans (le_of_lt hε)
    · have hE_pos : 0 < Lebesgue_measure E :=
        lt_of_le_of_ne (Lebesgue_outer_measure.nonneg E) (Ne.symm hE_zero)
      have hE_ne_bot : Lebesgue_measure E ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero hE_pos)
      let r : ℝ := (Lebesgue_measure E).toReal
      have hr_eq : (r : EReal) = Lebesgue_measure E := EReal.coe_toReal hE_fin.ne hE_ne_bot
      have hr_pos : 0 < r := EReal.coe_pos.mp (hr_eq.symm ▸ hE_pos)
      let δ := min (r / 2) ε'
      have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) hε'_pos
      have h_lt_sup : ((r - δ : ℝ) : EReal) < sSup { M | ∃ K, K ⊆ E ∧ IsCompact K ∧ M = Lebesgue_measure K } := by
        rw [← Lebesgue_measure.eq hE_meas, ← hr_eq, EReal.coe_lt_coe_iff]
        linarith
      obtain ⟨M, ⟨K, hKE, hK_compact, rfl⟩, hK_gt⟩ := lt_sSup_iff.mp h_lt_sup
      refine ⟨K, hK_compact, hKE, ?_⟩
      have hK_meas : LebesgueMeasurable K := hK_compact.isClosed.measurable
      have hK_fin : Lebesgue_measure K ≠ ⊤ := Lebesgue_outer_measure.finite_of_compact hK_compact
      have hK_ne_bot : Lebesgue_measure K ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg K))
      have h_eq : E = K ∪ (E \ K) := (Set.union_sdiff_cancel hKE).symm
      have h_disj : K ∩ (E \ K) = ∅ := by ext x; simp
      have h_add : Lebesgue_measure E = Lebesgue_measure K + Lebesgue_measure (E \ K) := by
        conv_lhs => rw [h_eq]
        exact Lebesgue_measure.union hK_meas (LebesgueMeasurable.sdiff hE_meas hK_meas) h_disj
      have h_diff_fin : Lebesgue_measure (E \ K) ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin.ne (Lebesgue_outer_measure.mono Set.sdiff_subset)
      have h_diff_ne_bot : Lebesgue_measure (E \ K) ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
      have h_real_add := congrArg EReal.toReal h_add
      rw [EReal.toReal_add hK_fin hK_ne_bot h_diff_fin h_diff_ne_bot] at h_real_add
      have hK_gt_real : r - δ < (Lebesgue_measure K).toReal := by
        rw [← EReal.coe_toReal hK_fin hK_ne_bot] at hK_gt
        exact EReal.coe_lt_coe_iff.mp hK_gt
      have h_diff_le_real : (Lebesgue_measure (E \ K)).toReal ≤ ε' := by
        have : δ ≤ ε' := min_le_right _ _
        linarith
      calc Lebesgue_outer_measure (E \ K)
          = ((Lebesgue_measure (E \ K)).toReal : EReal) := (EReal.coe_toReal h_diff_fin h_diff_ne_bot).symm
        _ ≤ (ε' : EReal) := EReal.coe_le_coe_iff.mpr h_diff_le_real
        _ ≤ ε := hε'_le
  tfae_have 4 → 5 := by
    intro h ε hε
    obtain ⟨F, hF_compact, hFE, hF_diff⟩ := h ε hε
    refine ⟨F, hF_compact, ?_⟩
    have h_symm : symmDiff F E = E \ F := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
    rw [h_symm]
    exact hF_diff
  tfae_have 5 → 3 := by
    intro h ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    have h2_pos : (0 : EReal) < (ε' / 2 : ℝ) := EReal.coe_pos.mpr (by positivity)
    obtain ⟨F, hF_compact, hF_symm⟩ := h (ε' / 2 : ℝ) h2_pos
    obtain ⟨R, hFR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace' d)).mp hF_compact.isBounded
    obtain ⟨U₁, hU₁_open, hFU₁, hU₁_diff⟩ := hF_compact.isClosed.measurable (ε' / 2 : ℝ) h2_pos
    let U := U₁ ∩ Metric.ball 0 R
    refine ⟨U, hU₁_open.inter Metric.isOpen_ball, Metric.isBounded_ball.subset Set.inter_subset_right, ?_⟩
    have hFU : F ⊆ U := Set.subset_inter hFU₁ hFR
    have h_symm_sub : symmDiff U E ⊆ (U₁ \ F) ∪ symmDiff F E := by
      intro x hx
      rcases Set.mem_symmDiff.mp hx with ⟨hxU, hxE⟩ | ⟨hxE, hxU⟩
      · by_cases hxF : x ∈ F
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hxF, hxE⟩))
        · exact Or.inl ⟨hxU.1, hxF⟩
      · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hxE, fun hxF => hxU (hFU hxF)⟩))
    calc Lebesgue_outer_measure (symmDiff U E)
        ≤ Lebesgue_outer_measure ((U₁ \ F) ∪ symmDiff F E) := Lebesgue_outer_measure.mono h_symm_sub
      _ ≤ Lebesgue_outer_measure (U₁ \ F) + Lebesgue_outer_measure (symmDiff F E) :=
          Lebesgue_outer_measure.union_le_add _ _
      _ ≤ ((ε' / 2 : ℝ) : EReal) + ((ε' / 2 : ℝ) : EReal) := add_le_add hU₁_diff hF_symm
      _ = (ε' : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ ≤ ε := hε'_le
  tfae_have 3 → 7 := by
    intro h ε hε
    obtain ⟨U, hU_open, hU_bdd, hU_symm⟩ := h ε hε
    exact ⟨U, hU_open.measurable, hU_bdd, hU_symm⟩
  tfae_have 7 → 6 := by
    intro h ε hε
    obtain ⟨E', hE'_meas, hE'_bdd, hE'_symm⟩ := h ε hε
    refine ⟨E', hE'_meas, ?_, hE'_symm⟩
    have h_cl : IsCompact (closure E') := Metric.isCompact_of_isClosed_isBounded isClosed_closure hE'_bdd.closure
    exact lt_of_le_of_lt (Lebesgue_outer_measure.mono subset_closure)
      (lt_top_iff_ne_top.mpr (Lebesgue_outer_measure.finite_of_compact h_cl))
  tfae_have 3 → 9 := by
    intro h ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    have h2_pos : (0 : EReal) < (ε' / 2 : ℝ) := EReal.coe_pos.mpr (by positivity)
    obtain ⟨U, hU_open, hU_bdd, hU_symm⟩ := h (ε' / 2 : ℝ) h2_pos
    by_cases hU_empty : U = ∅
    · refine ⟨0, ∅, fun _ hB => by simp at hB, ?_⟩
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      rw [← hU_empty]
      exact hU_symm.trans (le_of_lt (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hε'_le))
    have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU_empty
    by_cases hd : d = 0
    · subst hd
      have hU_univ : U = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hU_ne
        have : x = y := Subsingleton.elim x y
        exact this ▸ hy
      let B0 : Box 0 := DyadicCube 0 0
      refine ⟨0, {B0}, fun B hB => ?_, ?_⟩
      · simp only [Finset.mem_singleton] at hB
        subst hB
        exact ⟨0, rfl⟩
      · have h_union_univ : (⋃ B ∈ ({B0} : Finset (Box 0)), B.toSet) = Set.univ := by
          ext x
          simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_univ, iff_true, Box.mem_toSet]
          intro i
          exact Fin.elim0 i
        rw [h_union_univ, ← hU_univ]
        exact hU_symm.trans (le_of_lt (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hε'_le))
    push Not at hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨Q, hQ_union, hQ_dyadic, hQ_disj⟩ := hU_open.eq_union_boxes hd_pos U hU_ne
    have hU_fin : Lebesgue_outer_measure U ≠ ⊤ := by
      have h_cl : IsCompact (closure U) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
      exact ne_top_of_le_ne_top (Lebesgue_outer_measure.finite_of_compact h_cl)
        (Lebesgue_outer_measure.mono subset_closure)
    have hU_meas_eq : Lebesgue_outer_measure U = ∑' k, ((Q k).volume : EReal) := by
      rw [hQ_union, Lebesgue_outer_measure.union_of_almost_disjoint hQ_disj]
      congr 1
      ext k
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box]
    have hvol_nonneg : ∀ k, 0 ≤ (Q k).volume := fun k => Box.volume_nonneg _
    have hU_ne_bot : Lebesgue_outer_measure U ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg U))
    have hvol_summable : Summable (fun k => (Q k).volume) := by
      apply summable_of_sum_range_le hvol_nonneg
      intro N
      have h1 : (∑ k ∈ Finset.range N, ((Q k).volume : EReal)) ≤ ∑' k, ((Q k).volume : EReal) :=
        EReal.finset_sum_le_tsum hvol_nonneg _
      rw [← hU_meas_eq, ← EReal.coe_toReal hU_fin hU_ne_bot,
          ← EReal.coe_finset_sum (fun _ _ => hvol_nonneg _)] at h1
      exact EReal.coe_le_coe_iff.mp h1
    have h_tail_tendsto : Filter.atTop.Tendsto
        (fun N => ∑' k, (Q (k + N)).volume) (nhds 0) := by
      have h_eq : (fun N => ∑' k, (Q (k + N)).volume) =
          fun N => (∑' k, (Q k).volume) - ∑ k ∈ Finset.range N, (Q k).volume := by
        ext N
        have := hvol_summable.sum_add_tsum_nat_add N
        linarith
      rw [h_eq]
      have h_sum_tendsto := hvol_summable.hasSum.tendsto_sum_nat
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, (Q k).volume)).sub h_sum_tendsto
    obtain ⟨N, hN_le⟩ := (h_tail_tendsto.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε' / 2))).exists
    classical
    let m_of : ℕ → ℕ := fun k => (hQ_dyadic k).choose
    let a_of : ℕ → (Fin d → ℤ) := fun k => (hQ_dyadic k).choose_spec.choose
    have hQ_eq : ∀ k, Q k = DyadicCube (m_of k : ℤ) (a_of k) :=
      fun k => (hQ_dyadic k).choose_spec.choose_spec
    let n : ℕ := (Finset.range N).sup m_of
    let subcubes : ℕ → Finset (Box d) := fun k =>
      Finset.univ.image (fun c : Fin d → Fin (2 ^ (n - m_of k)) =>
        DyadicCube (n : ℤ) (fun i => (2 : ℤ) ^ (n - m_of k) * a_of k i + (c i : ℤ)))
    let F : Finset (Box d) := (Finset.range N).biUnion subcubes
    refine ⟨(n : ℤ), F, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_biUnion] at hB
      obtain ⟨k, _, hB_sub⟩ := hB
      rw [Finset.mem_image] at hB_sub
      obtain ⟨c, _, rfl⟩ := hB_sub
      exact ⟨_, rfl⟩
    · have hF_eq : (⋃ B ∈ F, B.toSet) = ⋃ k ∈ Finset.range N, (Q k).toSet := by
        ext x
        constructor
        · intro hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨B, hB, hxB⟩ := hx
          rw [Finset.mem_biUnion] at hB
          obtain ⟨k, hk, hB_sub⟩ := hB
          rw [Finset.mem_image] at hB_sub
          obtain ⟨c, _, rfl⟩ := hB_sub
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, ?_⟩⟩
          rw [hQ_eq k, dyadicCube_subdivide (Finset.le_sup hk)]
          exact Set.mem_iUnion.mpr ⟨c, hxB⟩
        · intro hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨k, hk, hxk⟩ := hx
          rw [hQ_eq k, dyadicCube_subdivide (Finset.le_sup hk)] at hxk
          obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp hxk
          refine Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨?_, hxc⟩⟩
          rw [Finset.mem_biUnion]
          exact ⟨k, hk, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩
      have hF_sub_U : (⋃ B ∈ F, B.toSet) ⊆ U := by
        rw [hF_eq, hQ_union]
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨k, _, hxk⟩ := hx
        exact ⟨k, hxk⟩
      have h_diff_sub : U \ (⋃ B ∈ F, B.toSet) ⊆ ⋃ k : ℕ, (Q (k + N)).toSet := by
        intro x ⟨hxU, hxF⟩
        rw [hQ_union] at hxU
        rw [hF_eq] at hxF
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
        have hkn : N ≤ k := by
          by_contra hklt
          push Not at hklt
          exact hxF (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hklt, hxk⟩⟩)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
        exact Set.mem_iUnion.mpr ⟨j, hxk⟩
      have h_symm_sub : symmDiff (⋃ B ∈ F, B.toSet) E ⊆ (U \ (⋃ B ∈ F, B.toSet)) ∪ symmDiff U E := by
        intro x hx
        rcases Set.mem_symmDiff.mp hx with ⟨hxF, hxE⟩ | ⟨hxE, hxF⟩
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hF_sub_U hxF, hxE⟩))
        · by_cases hxU : x ∈ U
          · exact Or.inl ⟨hxU, hxF⟩
          · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hxE, hxU⟩))
      have h_tail_ereal : Lebesgue_outer_measure (⋃ k : ℕ, (Q (k + N)).toSet) ≤ ((ε' / 2 : ℝ) : EReal) := by
        calc Lebesgue_outer_measure (⋃ k : ℕ, (Q (k + N)).toSet)
            ≤ ∑' k, Lebesgue_outer_measure (Q (k + N)).toSet := Lebesgue_outer_measure.union_le _
          _ = ∑' k, ((Q (k + N)).volume : EReal) := by
              congr 1; ext k
              rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box]
          _ = ((∑' k, (Q (k + N)).volume : ℝ) : EReal) :=
              (EReal.coe_tsum_of_nonneg (fun k => hvol_nonneg (k + N)) ((summable_nat_add_iff N).mpr hvol_summable)).symm
          _ ≤ ((ε' / 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hN_le
      calc Lebesgue_outer_measure (symmDiff (⋃ B ∈ F, B.toSet) E)
          ≤ Lebesgue_outer_measure ((U \ (⋃ B ∈ F, B.toSet)) ∪ symmDiff U E) :=
            Lebesgue_outer_measure.mono h_symm_sub
        _ ≤ Lebesgue_outer_measure (U \ (⋃ B ∈ F, B.toSet)) + Lebesgue_outer_measure (symmDiff U E) :=
            Lebesgue_outer_measure.union_le_add _ _
        _ ≤ Lebesgue_outer_measure (⋃ k : ℕ, (Q (k + N)).toSet) + Lebesgue_outer_measure (symmDiff U E) := by
            gcongr
            exact Lebesgue_outer_measure.mono h_diff_sub
        _ ≤ ((ε' / 2 : ℝ) : EReal) + ((ε' / 2 : ℝ) : EReal) := add_le_add h_tail_ereal hU_symm
        _ = (ε' : EReal) := by rw [← EReal.coe_add]; congr 1; ring
        _ ≤ ε := hε'_le
  tfae_have 9 → 8 := by
    intro h ε hε
    obtain ⟨n, F, _, hF_symm⟩ := h ε hε
    exact ⟨⋃ B ∈ F, B.toSet, ⟨F, rfl⟩, hF_symm⟩
  tfae_have 8 → 7 := by
    intro h ε hε
    obtain ⟨E', hE'_elem, hE'_symm⟩ := h ε hε
    exact ⟨E', IsElementary.measurable hE'_elem, IsElementary.isBounded hE'_elem, hE'_symm⟩
  tfae_finish

/-- Exercise 1.2.17 (Caratheodory criterion one direction). -/
theorem LebesgueMeasurable.caratheodory {d:ℕ} (E: Set (EuclideanSpace' d)) :
    [
      LebesgueMeasurable E,
      (∀ A: Set (EuclideanSpace' d), IsElementary A → Lebesgue_outer_measure A = Lebesgue_outer_measure (A ∩ E) + Lebesgue_outer_measure (A \ E)),
      (∀ (B:Box d),  Lebesgue_outer_measure B.toSet = Lebesgue_outer_measure (B.toSet ∩ E) + Lebesgue_outer_measure (B.toSet \ E))
    ].TFAE
  := by
  -- [Exercise solution]
  tfae_have 1 → 2 := by
    intro hE A hA
    have hA_meas : LebesgueMeasurable A := IsElementary.measurable hA
    have h_eq : A = (A ∩ E) ∪ (A \ E) := (Set.inter_union_sdiff A E).symm
    have h_disj : (A ∩ E) ∩ (A \ E) = ∅ := by ext x; simp
    show Lebesgue_measure A = Lebesgue_measure (A ∩ E) + Lebesgue_measure (A \ E)
    conv_lhs => rw [h_eq]
    exact Lebesgue_measure.union (LebesgueMeasurable.inter hA_meas hE)
      (LebesgueMeasurable.sdiff hA_meas hE) h_disj
  tfae_have 2 → 3 := fun h B => h B.toSet (IsElementary.box B)
  tfae_have 3 → 1 := by
    intro h
    by_cases hd : d = 0
    · subst hd
      have h_open : IsOpen E := by
        by_cases hE_ne : E.Nonempty
        · have h_univ : E = Set.univ := by
            ext x
            simp only [Set.mem_univ, iff_true]
            obtain ⟨y, hy⟩ := hE_ne
            have : x = y := Subsingleton.elim x y
            exact this ▸ hy
          rw [h_univ]; exact isOpen_univ
        · rw [Set.not_nonempty_iff_eq_empty.mp hE_ne]; exact isOpen_empty
      exact h_open.measurable
    push Not at hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let B : ℕ → Box d := fun k => ⟨fun _ => BoundedInterval.Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1)⟩
    have h_cover : (⋃ k : ℕ, (B k).toSet) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Box.mem_toSet, B, BoundedInterval.set_Ioo,
        Set.mem_Ioo]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      refine ⟨k, fun i => ?_⟩
      have h_coord : |x i| ≤ ‖x‖ := EuclideanSpace'.coord_le_norm x i
      rw [abs_le] at h_coord
      constructor <;> linarith
    have hE_eq : E = ⋃ k : ℕ, E ∩ (B k).toSet := by
      rw [← Set.inter_iUnion, h_cover, Set.inter_univ]
    rw [hE_eq]
    apply LebesgueMeasurable.countable_union
    intro k
    have hBk_open : IsOpen (B k).toSet := by
      have h_eq : (B k).toSet =
          ⋂ i : Fin d, { x : EuclideanSpace' d | x i ∈ Set.Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1) } := by
        ext x
        simp [Box.mem_toSet, B, BoundedInterval.set_Ioo]
      rw [h_eq]
      exact isOpen_iInter_of_finite (fun i =>
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i))
    intro ε hε
    obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
      cases ε with
      | bot => exact absurd hε (not_lt.mpr bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
    have h_fin_Bk : Lebesgue_outer_measure (B k).toSet ≠ ⊤ := by
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box (B k))]
      exact EReal.coe_ne_top _
    have h_fin_inter : Lebesgue_outer_measure (E ∩ (B k).toSet) ≠ ⊤ :=
      ne_top_of_le_ne_top h_fin_Bk (Lebesgue_outer_measure.mono Set.inter_subset_right)
    have h_ne_bot_inter : Lebesgue_outer_measure (E ∩ (B k).toSet) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    obtain ⟨S, hS_cover, hS_vol⟩ :=
      Lebesgue_outer_measure.exists_cover_close hd_pos (E ∩ (B k).toSet) (ε' / 2) (by positivity) h_fin_inter
    let δ : ℕ → ℝ := fun n => (ε' / 2) / 2 ^ (n + 1)
    have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
    choose U' hU'_sub hU'_open hU'_vol using fun n => Box.inflate (S n) (δ n) (hδ_pos n)
    let U := ⋃ n, interior (U' n).toSet ∩ (B k).toSet
    refine ⟨U, isOpen_iUnion (fun n => (hU'_open n).inter hBk_open), ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hS_cover hx)
      exact Set.mem_iUnion.mpr ⟨n, hU'_sub n hxn, hx.2⟩
    · let W : ℕ → Box d := fun n => ⟨fun i => (U' n).side i ∩ (B k).side i⟩
      have hW_eq : ∀ n, (W n).toSet = (U' n).toSet ∩ (B k).toSet := by
        intro n; ext x; simp only [W, Box.mem_toSet, Set.mem_inter_iff, BoundedInterval.inter_eq]
        exact forall_and
      have hW_vol_le : ∀ n, |(W n)|ᵥ ≤ |(U' n)|ᵥ := by
        intro n
        rw [← IsElementary.measure_of_box (W n), ← IsElementary.measure_of_box (U' n)]
        exact IsElementary.measure_mono (IsElementary.box (W n)) (IsElementary.box (U' n))
          (by rw [hW_eq n]; exact Set.inter_subset_left)
      have hW_split : ∀ n, ((W n).volume : EReal) =
          Lebesgue_outer_measure ((W n).toSet ∩ E) + Lebesgue_outer_measure ((W n).toSet \ E) := by
        intro n
        rw [← IsElementary.measure_of_box (W n),
            ← Lebesgue_outer_measure.elementary (W n).toSet (IsElementary.box (W n))]
        exact h (W n)
      have h_cover_E : E ∩ (B k).toSet ⊆ ⋃ n, (W n).toSet ∩ E := by
        intro x ⟨hxE, hxB⟩
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hS_cover ⟨hxE, hxB⟩)
        refine Set.mem_iUnion.mpr ⟨n, ?_, hxE⟩
        rw [hW_eq n]
        exact ⟨interior_subset (hU'_sub n hxn), hxB⟩
      have h_diff_sub : U \ (E ∩ (B k).toSet) ⊆ ⋃ n, (W n).toSet \ E := by
        intro x ⟨hxU, hxnot⟩
        obtain ⟨n, hxn_int, hxn_B⟩ := Set.mem_iUnion.mp hxU
        refine Set.mem_iUnion.mpr ⟨n, ?_, fun hxE => hxnot ⟨hxE, hxn_B⟩⟩
        rw [hW_eq n]
        exact ⟨interior_subset hxn_int, hxn_B⟩
      have h_sum1 : Lebesgue_outer_measure (E ∩ (B k).toSet) ≤
          ∑' n, Lebesgue_outer_measure ((W n).toSet ∩ E) :=
        (Lebesgue_outer_measure.mono h_cover_E).trans (Lebesgue_outer_measure.union_le _)
      have h_sum2 : Lebesgue_outer_measure (U \ (E ∩ (B k).toSet)) ≤
          ∑' n, Lebesgue_outer_measure ((W n).toSet \ E) :=
        (Lebesgue_outer_measure.mono h_diff_sub).trans (Lebesgue_outer_measure.union_le _)
      have h_sum_add : ∑' n, Lebesgue_outer_measure ((W n).toSet ∩ E) +
          ∑' n, Lebesgue_outer_measure ((W n).toSet \ E) = ∑' n, ((W n).volume : EReal) := by
        rw [EReal.tsum_eq_coe_ennreal (fun n => Lebesgue_outer_measure.nonneg _),
            EReal.tsum_eq_coe_ennreal (fun n => Lebesgue_outer_measure.nonneg _),
            ← EReal.coe_ennreal_add, ← tsum_add]
        have h_eq_fn : (fun n => ((W n).volume : EReal)) = fun n =>
            (((Lebesgue_outer_measure ((W n).toSet ∩ E)).toENNReal +
              (Lebesgue_outer_measure ((W n).toSet \ E)).toENNReal : ENNReal) : EReal) := by
          ext n
          rw [EReal.coe_ennreal_add,
              EReal.coe_toENNReal (Lebesgue_outer_measure.nonneg _),
              EReal.coe_toENNReal (Lebesgue_outer_measure.nonneg _),
              ← hW_split n]
        rw [h_eq_fn]
        let φ : ENNReal →+ EReal := {
          toFun := (↑·)
          map_zero' := rfl
          map_add' := EReal.coe_ennreal_add
        }
        exact (Summable.map_tsum CompleteLattice.summable φ continuous_coe_ennreal_ereal)
      have hδ_sum : ∑' n, δ n = ε' / 2 := by
        simpa [δ] using tsum_geometric_eps (ε' / 2) (by positivity)
      have hδ_summable : Summable δ := by
        dsimp [δ]
        have h_eq : (fun n => (ε' / 2) / 2 ^ (n + 1)) = fun n => (ε' / 4) * (1 / 2 : ℝ) ^ n := by
          ext n; rw [div_pow, one_pow]; field_simp; ring
        rw [h_eq]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hS_summable : Summable (fun n => (S n).volume) := by
        apply summable_of_sum_range_le (fun n => Box.volume_nonneg _)
        intro N
        have h1 : (∑ n ∈ Finset.range N, ((S n).volume : EReal)) ≤ ∑' n, ((S n).volume : EReal) :=
          EReal.finset_sum_le_tsum (fun n => Box.volume_nonneg _) _
        have h2 := h1.trans hS_vol
        rw [← EReal.coe_finset_sum (fun _ _ => Box.volume_nonneg _),
            ← EReal.coe_toReal h_fin_inter h_ne_bot_inter, ← EReal.coe_add] at h2
        exact EReal.coe_le_coe_iff.mp h2
      have h_tsum_bound : ∑' n, ((W n).volume : EReal) ≤
          Lebesgue_outer_measure (E ∩ (B k).toSet) + (ε' : EReal) := by
        calc ∑' n, ((W n).volume : EReal)
            ≤ ∑' n, ((U' n).volume : EReal) := by
              rw [EReal.tsum_eq_coe_ennreal (fun n => EReal.coe_nonneg.mpr (Box.volume_nonneg _)),
                  EReal.tsum_eq_coe_ennreal (fun n => EReal.coe_nonneg.mpr (Box.volume_nonneg _))]
              apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
              apply tsum_le_tsum
              intro n
              exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (by
                rw [EReal.coe_toENNReal (EReal.coe_nonneg.mpr (Box.volume_nonneg _)),
                    EReal.coe_toENNReal (EReal.coe_nonneg.mpr (Box.volume_nonneg _))]
                exact EReal.coe_le_coe_iff.mpr (hW_vol_le n))
          _ ≤ ∑' n, (((S n).volume + δ n : ℝ) : EReal) := by
              have h_nn : ∀ n, 0 ≤ (S n).volume + δ n := fun n =>
                add_nonneg (Box.volume_nonneg _) (le_of_lt (hδ_pos n))
              exact EReal.tsum_le_coe_tsum_of_forall_le
                (fun n => EReal.coe_nonneg.mpr (Box.volume_nonneg _)) h_nn
                (hS_summable.add hδ_summable) (fun n => EReal.coe_le_coe_iff.mpr (hU'_vol n))
          _ = (((∑' n, (S n).volume) + (∑' n, δ n) : ℝ) : EReal) := by
              have h_nn : ∀ n, 0 ≤ (S n).volume + δ n := fun n =>
                add_nonneg (Box.volume_nonneg _) (le_of_lt (hδ_pos n))
              rw [← EReal.coe_tsum_of_nonneg h_nn (hS_summable.add hδ_summable),
                  hS_summable.tsum_add hδ_summable]
          _ = (((∑' n, (S n).volume : ℝ) : EReal)) + ((ε' / 2 : ℝ) : EReal) := by
              rw [hδ_sum, EReal.coe_add]
          _ ≤ (Lebesgue_outer_measure (E ∩ (B k).toSet) + ((ε' / 2 : ℝ) : EReal)) + ((ε' / 2 : ℝ) : EReal) := by
              gcongr
              rw [EReal.coe_tsum_of_nonneg (fun n => Box.volume_nonneg _) hS_summable]
              exact hS_vol
          _ = Lebesgue_outer_measure (E ∩ (B k).toSet) + (ε' : EReal) := by
              rw [add_assoc, ← EReal.coe_add]
              congr 2
              ring
      have h_combined : Lebesgue_outer_measure (E ∩ (B k).toSet) +
          Lebesgue_outer_measure (U \ (E ∩ (B k).toSet)) ≤
          Lebesgue_outer_measure (E ∩ (B k).toSet) + (ε' : EReal) :=
        (add_le_add h_sum1 h_sum2).trans (h_sum_add.symm ▸ h_tsum_bound)
      have h_diff_le : Lebesgue_outer_measure (U \ (E ∩ (B k).toSet)) ≤ (ε' : EReal) := by
        have h1 := EReal.sub_le_of_le_add' h_combined
        have h_cancel : Lebesgue_outer_measure (E ∩ (B k).toSet) +
            Lebesgue_outer_measure (U \ (E ∩ (B k).toSet)) -
            Lebesgue_outer_measure (E ∩ (B k).toSet) =
            Lebesgue_outer_measure (U \ (E ∩ (B k).toSet)) := by
          rw [← EReal.coe_toReal h_fin_inter h_ne_bot_inter]
          exact EReal.add_sub_cancel_left
        rwa [h_cancel] at h1
      exact h_diff_le.trans hε'_le
  tfae_finish

theorem Bornology.IsBounded.inElementary {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) : ∃ (A: Set (EuclideanSpace' d)), IsElementary A ∧ E ⊆ A :=
  IsElementary.contains_bounded hE

noncomputable def inner_measure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) : ℝ := (Lebesgue_measure hE.inElementary.choose).toReal - (Lebesgue_measure (hE.inElementary.choose \ E)).toReal

private lemma LebesgueMeasurable.caratheodory_all {d : ℕ} {A : Set (EuclideanSpace' d)}
    (hA : LebesgueMeasurable A) (S : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure S = Lebesgue_outer_measure (S ∩ A) + Lebesgue_outer_measure (S \ A) := by
  apply le_antisymm
  · have h_eq : S = (S ∩ A) ∪ (S \ A) := (Set.inter_union_sdiff S A).symm
    conv_lhs => rw [h_eq]
    exact Lebesgue_outer_measure.union_le_add _ _
  · by_cases h_top : Lebesgue_outer_measure S = ⊤
    · rw [h_top]; exact le_top
    · have h_eps_pos : ∀ n : ℕ, (0 : EReal) < (1 / ((n : ℝ) + 1) : ℝ) :=
        fun n => EReal.coe_pos.mpr (by positivity)
      choose U hU_open hSU hU_le using fun n =>
        Lebesgue_outer_measure.exists_open_superset_measure_le S _ (h_eps_pos n)
      let F := ⋂ n : ℕ, U n
      have hSF : S ⊆ F := Set.subset_iInter hSU
      have hF_meas : LebesgueMeasurable F :=
        LebesgueMeasurable.countable_inter (fun n => (hU_open n).measurable)
      have hF_le : Lebesgue_outer_measure F ≤ Lebesgue_outer_measure S := by
        apply EReal.le_of_forall_pos_le_add'
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have h_inv : 1 / ((n : ℝ) + 1) ≤ ε := by
          have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
          exact (one_div_le (by positivity) hε).mpr (le_of_lt h1)
        calc Lebesgue_outer_measure F
            ≤ Lebesgue_outer_measure (U n) := Lebesgue_outer_measure.mono (Set.iInter_subset U n)
          _ ≤ Lebesgue_outer_measure S + (1 / ((n : ℝ) + 1) : ℝ) := hU_le n
          _ ≤ Lebesgue_outer_measure S + (ε : EReal) :=
              add_le_add_right (EReal.coe_le_coe_iff.mpr h_inv) _
      have h_disj : (F ∩ A) ∩ (F \ A) = ∅ := by ext x; simp
      have hF_eq : F = (F ∩ A) ∪ (F \ A) := (Set.inter_union_sdiff F A).symm
      calc Lebesgue_outer_measure (S ∩ A) + Lebesgue_outer_measure (S \ A)
          ≤ Lebesgue_outer_measure (F ∩ A) + Lebesgue_outer_measure (F \ A) :=
            add_le_add (Lebesgue_outer_measure.mono (Set.inter_subset_inter_left A hSF))
              (Lebesgue_outer_measure.mono (Set.sdiff_subset_sdiff_left hSF))
        _ = Lebesgue_measure (F ∩ A) + Lebesgue_measure (F \ A) := rfl
        _ = Lebesgue_measure ((F ∩ A) ∪ (F \ A)) :=
            (Lebesgue_measure.union (LebesgueMeasurable.inter hF_meas hA)
              (LebesgueMeasurable.sdiff hF_meas hA) h_disj).symm
        _ = Lebesgue_outer_measure F := by rw [← hF_eq]; rfl
        _ ≤ Lebesgue_outer_measure S := hF_le

/-- Exercise 1.2.18(i) (Inner measure). -/
theorem inner_measure.eq {d:ℕ} {E A: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E)
  (hA: IsElementary A) (hsub: E ⊆ A) : inner_measure hE = Lebesgue_measure A - Lebesgue_outer_measure (A \ E) := by
  -- [Exercise solution]
  unfold inner_measure
  let A₀ := hE.inElementary.choose
  have hA₀ : IsElementary A₀ := hE.inElementary.choose_spec.1
  have hsub₀ : E ⊆ A₀ := hE.inElementary.choose_spec.2
  have h_fin_A : Lebesgue_measure A ≠ ⊤ := by
    unfold Lebesgue_measure
    rw [Lebesgue_outer_measure.elementary A hA]
    exact EReal.coe_ne_top _
  have h_fin_A₀ : Lebesgue_measure A₀ ≠ ⊤ := by
    unfold Lebesgue_measure
    rw [Lebesgue_outer_measure.elementary A₀ hA₀]
    exact EReal.coe_ne_top _
  have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ := fun S =>
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg S))
  have h_fin_AE : Lebesgue_outer_measure (A \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_fin_A₀E : Lebesgue_outer_measure (A₀ \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A₀ (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_fin_AA₀ : Lebesgue_outer_measure (A \ A₀) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_fin_A₀A : Lebesgue_outer_measure (A₀ \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A₀ (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_union_1 : Lebesgue_measure (A ∪ A₀) = Lebesgue_measure A + Lebesgue_measure (A₀ \ A) := by
    have h_eq : A ∪ A₀ = A ∪ (A₀ \ A) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    have h_disj : A ∩ (A₀ \ A) = ∅ := by ext x; simp
    rw [h_eq]
    exact Lebesgue_measure.union (IsElementary.measurable hA)
      (LebesgueMeasurable.sdiff (IsElementary.measurable hA₀) (IsElementary.measurable hA)) h_disj
  have h_union_2 : Lebesgue_measure (A ∪ A₀) = Lebesgue_measure A₀ + Lebesgue_measure (A \ A₀) := by
    have h_eq : A ∪ A₀ = A₀ ∪ (A \ A₀) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    have h_disj : A₀ ∩ (A \ A₀) = ∅ := by ext x; simp
    rw [h_eq]
    exact Lebesgue_measure.union (IsElementary.measurable hA₀)
      (LebesgueMeasurable.sdiff (IsElementary.measurable hA) (IsElementary.measurable hA₀)) h_disj
  have h_car_1 := LebesgueMeasurable.caratheodory_all (IsElementary.measurable hA) ((A ∪ A₀) \ E)
  have h_inter_1 : ((A ∪ A₀) \ E) ∩ A = A \ E := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have h_sdiff_1 : ((A ∪ A₀) \ E) \ A = A₀ \ A := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨⟨hxA | hxA₀, hxE⟩, hxnA⟩
      · exact absurd hxA hxnA
      · exact ⟨hxA₀, hxnA⟩
    · rintro ⟨hxA₀, hxnA⟩
      exact ⟨⟨Or.inr hxA₀, fun hxE => hxnA (hsub hxE)⟩, hxnA⟩
  rw [h_inter_1, h_sdiff_1] at h_car_1
  have h_car_2 := LebesgueMeasurable.caratheodory_all (IsElementary.measurable hA₀) ((A ∪ A₀) \ E)
  have h_inter_2 : ((A ∪ A₀) \ E) ∩ A₀ = A₀ \ E := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have h_sdiff_2 : ((A ∪ A₀) \ E) \ A₀ = A \ A₀ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨⟨hxA | hxA₀, hxE⟩, hxnA₀⟩
      · exact ⟨hxA, hxnA₀⟩
      · exact absurd hxA₀ hxnA₀
    · rintro ⟨hxA, hxnA₀⟩
      exact ⟨⟨Or.inl hxA, fun hxE => hxnA₀ (hsub₀ hxE)⟩, hxnA₀⟩
  rw [h_inter_2, h_sdiff_2] at h_car_2
  have hr_union : (Lebesgue_measure A).toReal + (Lebesgue_measure (A₀ \ A)).toReal =
      (Lebesgue_measure A₀).toReal + (Lebesgue_measure (A \ A₀)).toReal := by
    have h_eq := congrArg EReal.toReal (h_union_1.symm.trans h_union_2)
    change (Lebesgue_outer_measure A + Lebesgue_outer_measure (A₀ \ A)).toReal =
      (Lebesgue_outer_measure A₀ + Lebesgue_outer_measure (A \ A₀)).toReal at h_eq
    change Lebesgue_outer_measure A ≠ ⊤ at h_fin_A
    change Lebesgue_outer_measure A₀ ≠ ⊤ at h_fin_A₀
    rw [EReal.toReal_add h_fin_A (h_ne_bot _) h_fin_A₀A (h_ne_bot _),
        EReal.toReal_add h_fin_A₀ (h_ne_bot _) h_fin_AA₀ (h_ne_bot _)] at h_eq
    exact h_eq
  have hr_diff : (Lebesgue_outer_measure (A \ E)).toReal + (Lebesgue_outer_measure (A₀ \ A)).toReal =
      (Lebesgue_outer_measure (A₀ \ E)).toReal + (Lebesgue_outer_measure (A \ A₀)).toReal := by
    have h_eq := congrArg EReal.toReal (h_car_1.symm.trans h_car_2)
    rw [EReal.toReal_add h_fin_AE (h_ne_bot _) h_fin_A₀A (h_ne_bot _),
        EReal.toReal_add h_fin_A₀E (h_ne_bot _) h_fin_AA₀ (h_ne_bot _)] at h_eq
    exact h_eq
  have h_real_eq : (Lebesgue_measure A₀).toReal - (Lebesgue_measure (A₀ \ E)).toReal =
      (Lebesgue_measure A).toReal - (Lebesgue_outer_measure (A \ E)).toReal := by
    change (Lebesgue_measure A₀).toReal - (Lebesgue_outer_measure (A₀ \ E)).toReal =
      (Lebesgue_measure A).toReal - (Lebesgue_outer_measure (A \ E)).toReal
    change (Lebesgue_measure A).toReal + (Lebesgue_outer_measure (A₀ \ A)).toReal =
      (Lebesgue_measure A₀).toReal + (Lebesgue_outer_measure (A \ A₀)).toReal at hr_union
    linarith
  rw [h_real_eq, EReal.coe_sub, EReal.coe_toReal h_fin_A (h_ne_bot _),
      EReal.coe_toReal h_fin_AE (h_ne_bot _)]

/-- Exercise 1.2.18(ii) (Inner measure). -/
theorem inner_measure.le {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E)
  : inner_measure hE ≤ Lebesgue_outer_measure E := by
  -- [Exercise solution]
  let A := hE.inElementary.choose
  have hA : IsElementary A := hE.inElementary.choose_spec.1
  have hsub : E ⊆ A := hE.inElementary.choose_spec.2
  have h_fin_A : Lebesgue_outer_measure A ≠ ⊤ := by
    rw [Lebesgue_outer_measure.elementary A hA]; exact EReal.coe_ne_top _
  have h_fin_E : Lebesgue_outer_measure E ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono hsub)
  have h_fin_AE : Lebesgue_outer_measure (A \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ := fun S =>
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg S))
  have h_subadd : Lebesgue_outer_measure A ≤ Lebesgue_outer_measure E + Lebesgue_outer_measure (A \ E) := by
    have h_eq : A = E ∪ (A \ E) := (Set.union_sdiff_cancel hsub).symm
    conv_lhs => rw [h_eq]
    exact Lebesgue_outer_measure.union_le_add E (A \ E)
  rw [← EReal.coe_toReal h_fin_A (h_ne_bot _), ← EReal.coe_toReal h_fin_E (h_ne_bot _),
      ← EReal.coe_toReal h_fin_AE (h_ne_bot _), ← EReal.coe_add] at h_subadd
  have h_real : (Lebesgue_outer_measure A).toReal ≤
      (Lebesgue_outer_measure E).toReal + (Lebesgue_outer_measure (A \ E)).toReal :=
    EReal.coe_le_coe_iff.mp h_subadd
  rw [← EReal.coe_toReal h_fin_E (h_ne_bot _)]
  apply EReal.coe_le_coe_iff.mpr
  unfold inner_measure
  change (Lebesgue_outer_measure A).toReal - (Lebesgue_outer_measure (A \ E)).toReal ≤
    (Lebesgue_outer_measure E).toReal
  linarith

/-- Exercise 1.2.18(ii') (Inner measure). -/
theorem inner_measure.eq_iff {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E)
  : inner_measure hE = Lebesgue_outer_measure E ↔ LebesgueMeasurable E := by
  -- [Exercise solution]
  let A := hE.inElementary.choose
  have hA : IsElementary A := hE.inElementary.choose_spec.1
  have hsub : E ⊆ A := hE.inElementary.choose_spec.2
  have h_fin_A : Lebesgue_outer_measure A ≠ ⊤ := by
    rw [Lebesgue_outer_measure.elementary A hA]; exact EReal.coe_ne_top _
  have h_fin_E : Lebesgue_outer_measure E ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono hsub)
  have h_fin_AE : Lebesgue_outer_measure (A \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono Set.sdiff_subset)
  have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ := fun S =>
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg S))
  constructor
  · intro h_eq
    have h_eps_pos : ∀ n : ℕ, (0 : EReal) < (1 / ((n : ℝ) + 1) : ℝ) :=
      fun n => EReal.coe_pos.mpr (by positivity)
    choose U hU_open hEU hU_le using fun n =>
      Lebesgue_outer_measure.exists_open_superset_measure_le E _ (h_eps_pos n)
    let F := (⋂ n : ℕ, U n) ∩ A
    have hEF : E ⊆ F := Set.subset_inter (Set.subset_iInter hEU) hsub
    have hFA : F ⊆ A := Set.inter_subset_right
    have hF_meas : LebesgueMeasurable F :=
      LebesgueMeasurable.inter (LebesgueMeasurable.countable_inter (fun n => (hU_open n).measurable))
        (IsElementary.measurable hA)
    have hF_eq : Lebesgue_measure F = Lebesgue_outer_measure E := by
      apply le_antisymm
      · apply EReal.le_of_forall_pos_le_add'
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have h_inv : 1 / ((n : ℝ) + 1) ≤ ε := by
          have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
          exact (one_div_le (by positivity) hε).mpr (le_of_lt h1)
        calc Lebesgue_measure F
            ≤ Lebesgue_outer_measure (U n) :=
              Lebesgue_outer_measure.mono (Set.inter_subset_left.trans (Set.iInter_subset U n))
          _ ≤ Lebesgue_outer_measure E + (1 / ((n : ℝ) + 1) : ℝ) := hU_le n
          _ ≤ Lebesgue_outer_measure E + (ε : EReal) :=
              add_le_add_right (EReal.coe_le_coe_iff.mpr h_inv) _
      · exact Lebesgue_outer_measure.mono hEF
    have h_car := LebesgueMeasurable.caratheodory_all hF_meas (A \ E)
    have h_inter_eq : (A \ E) ∩ F = F \ E := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; exact ⟨fun ⟨⟨_, hxE⟩, hxF⟩ => ⟨hxF, hxE⟩, fun ⟨hxF, hxE⟩ => ⟨⟨hFA hxF, hxE⟩, hxF⟩⟩
    have h_sdiff_eq : (A \ E) \ F = A \ F := by
      ext x; simp only [Set.mem_sdiff]; exact ⟨fun ⟨⟨hxA, _⟩, hxF⟩ => ⟨hxA, hxF⟩, fun ⟨hxA, hxF⟩ => ⟨⟨hxA, fun hxE => hxF (hEF hxE)⟩, hxF⟩⟩
    rw [h_inter_eq, h_sdiff_eq] at h_car
    have h_add_A : Lebesgue_measure A = Lebesgue_measure F + Lebesgue_measure (A \ F) := by
      have h_eqA : A = F ∪ (A \ F) := (Set.union_sdiff_cancel hFA).symm
      have h_disj : F ∩ (A \ F) = ∅ := by ext x; simp
      conv_lhs => rw [h_eqA]
      exact Lebesgue_measure.union hF_meas (LebesgueMeasurable.sdiff (IsElementary.measurable hA) hF_meas) h_disj
    have h_fin_FE : Lebesgue_outer_measure (F \ E) ≠ ⊤ :=
      ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono (Set.sdiff_subset.trans hFA))
    have h_fin_AF : Lebesgue_outer_measure (A \ F) ≠ ⊤ :=
      ne_top_of_le_ne_top h_fin_A (Lebesgue_outer_measure.mono Set.sdiff_subset)
    have hr_inner : (Lebesgue_outer_measure A).toReal - (Lebesgue_outer_measure (A \ E)).toReal =
        (Lebesgue_outer_measure E).toReal := by
      have h1 : Lebesgue_outer_measure E = Lebesgue_measure A - Lebesgue_outer_measure (A \ E) :=
        h_eq.symm.trans (inner_measure.eq hE hA hsub)
      have h1_real := congrArg EReal.toReal h1
      change (Lebesgue_outer_measure E).toReal =
        (Lebesgue_outer_measure A - Lebesgue_outer_measure (A \ E)).toReal at h1_real
      rw [EReal.toReal_sub h_fin_A (h_ne_bot _) h_fin_AE (h_ne_bot _)] at h1_real
      linarith
    have hr_car : (Lebesgue_outer_measure (A \ E)).toReal =
        (Lebesgue_outer_measure (F \ E)).toReal + (Lebesgue_outer_measure (A \ F)).toReal := by
      have := congrArg EReal.toReal h_car
      rwa [EReal.toReal_add h_fin_FE (h_ne_bot _) h_fin_AF (h_ne_bot _)] at this
    have hr_addA : (Lebesgue_outer_measure A).toReal =
        (Lebesgue_outer_measure E).toReal + (Lebesgue_outer_measure (A \ F)).toReal := by
      have := congrArg EReal.toReal h_add_A
      rw [hF_eq] at this
      change (Lebesgue_outer_measure A).toReal =
        (Lebesgue_outer_measure E + Lebesgue_outer_measure (A \ F)).toReal at this
      rwa [EReal.toReal_add h_fin_E (h_ne_bot _) h_fin_AF (h_ne_bot _)] at this
    have hr_FE_zero : (Lebesgue_outer_measure (F \ E)).toReal = 0 := by linarith
    have h_FE_null : IsNull (F \ E) := by
      show Lebesgue_outer_measure (F \ E) = 0
      rw [← EReal.coe_toReal h_fin_FE (h_ne_bot _), hr_FE_zero, EReal.coe_zero]
    have h_E_eq : E = F \ (F \ E) := by
      ext x; simp only [Set.mem_sdiff]; exact ⟨fun hx => ⟨hEF hx, fun h => h.2 hx⟩, fun ⟨hxF, h⟩ => by_contra fun hxE => h ⟨hxF, hxE⟩⟩
    rw [h_E_eq]
    exact LebesgueMeasurable.sdiff hF_meas h_FE_null.measurable
  · intro hE_meas
    have h_add : Lebesgue_measure A = Lebesgue_measure E + Lebesgue_measure (A \ E) := by
      have h_eq : A = E ∪ (A \ E) := (Set.union_sdiff_cancel hsub).symm
      have h_disj : E ∩ (A \ E) = ∅ := by ext x; simp
      conv_lhs => rw [h_eq]
      exact Lebesgue_measure.union hE_meas (LebesgueMeasurable.sdiff (IsElementary.measurable hA) hE_meas) h_disj
    have hr_add : (Lebesgue_measure A).toReal =
        (Lebesgue_measure E).toReal + (Lebesgue_measure (A \ E)).toReal := by
      have := congrArg EReal.toReal h_add
      unfold Lebesgue_measure at this
      rwa [EReal.toReal_add h_fin_E (h_ne_bot _) h_fin_AE (h_ne_bot _)] at this
    have hr_inner : inner_measure hE = (Lebesgue_outer_measure E).toReal := by
      unfold inner_measure
      change (Lebesgue_measure A).toReal - (Lebesgue_measure (A \ E)).toReal = (Lebesgue_measure E).toReal
      linarith
    rw [hr_inner, EReal.coe_toReal h_fin_E (h_ne_bot _)]

def IsFσ  {X:Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T

private lemma LebesgueMeasurable.exists_Gδ_sdiff_null {d : ℕ} {E : Set (EuclideanSpace' d)}
    (hE : LebesgueMeasurable E) : ∃ F, ∃ N, IsGδ F ∧ IsNull N ∧ E = F \ N := by
  have h_eps_pos : ∀ n : ℕ, (0 : EReal) < (1 / ((n : ℝ) + 1) : ℝ) :=
    fun n => EReal.coe_pos.mpr (by positivity)
  choose U hU_open hEU hU_diff using fun n => hE _ (h_eps_pos n)
  let F := ⋂ n : ℕ, U n
  let N := F \ E
  refine ⟨F, N, IsGδ.iInter_of_isOpen hU_open, ?_, ?_⟩
  · apply le_antisymm _ (Lebesgue_outer_measure.nonneg N)
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have h_inv : 1 / ((n : ℝ) + 1) ≤ ε := by
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
      exact (one_div_le (by positivity) hε).mpr (le_of_lt h1)
    have hN_sub : N ⊆ U n \ E := Set.sdiff_subset_sdiff_left (Set.iInter_subset U n)
    calc Lebesgue_outer_measure N
        ≤ Lebesgue_outer_measure (U n \ E) := Lebesgue_outer_measure.mono hN_sub
      _ ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := hU_diff n
      _ ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr h_inv
  · ext x
    simp only [N, F, Set.mem_sdiff, Set.mem_iInter]
    exact ⟨fun hx => ⟨fun n => hEU n hx, fun h => h.2 hx⟩,
      fun ⟨hxF, hxnot⟩ => by_contra fun hxE => hxnot ⟨hxF, hxE⟩⟩

/-- Exercise 1.2.19 -/
theorem LebesgueMeasurable.TFAE' {d:ℕ} (E: Set (EuclideanSpace' d)) :
    [
      LebesgueMeasurable E,
      (∃ F, ∃ N, IsGδ F ∧ IsNull N ∧ E = F \ N),
      (∃ F, ∃ N, IsFσ F ∧ IsNull N ∧ E = F ∪ N)
    ].TFAE
  := by
  -- [Exercise solution]
  tfae_have 1 → 2 := LebesgueMeasurable.exists_Gδ_sdiff_null
  tfae_have 2 → 1 := by
    rintro ⟨F, N, hF_Gδ, hN_null, rfl⟩
    obtain ⟨U, hU_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hF_Gδ
    have hU_meas : LebesgueMeasurable (⋂ n, U n) :=
      LebesgueMeasurable.countable_inter (fun n => (hU_open n).measurable)
    exact LebesgueMeasurable.sdiff hU_meas hN_null.measurable
  tfae_have 1 → 3 := by
    intro hE
    have hEc : LebesgueMeasurable Eᶜ := hE.complement
    obtain ⟨G, N, hG_Gδ, hN_null, hEc_eq⟩ := LebesgueMeasurable.exists_Gδ_sdiff_null hEc
    obtain ⟨U, hU_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG_Gδ
    let F := (⋂ n : ℕ, U n)ᶜ
    have hF_Fσ : IsFσ F := by
      refine ⟨Set.range (fun n : ℕ => (U n)ᶜ), ?_, Set.countable_range _, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (hU_open n).isClosed_compl
      · ext x
        simp only [F, Set.mem_compl_iff, Set.mem_iInter, Set.mem_sUnion, Set.mem_range, not_forall]
        constructor
        · rintro ⟨n, hn⟩; exact ⟨(U n)ᶜ, ⟨n, rfl⟩, hn⟩
        · rintro ⟨_, ⟨n, rfl⟩, hn⟩; exact ⟨n, hn⟩
    refine ⟨F, N, hF_Fσ, hN_null, ?_⟩
    have hE_eq : E = (Eᶜ)ᶜ := (compl_compl E).symm
    rw [hE_eq, hEc_eq]
    ext x
    simp only [F, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    tauto
  tfae_have 3 → 1 := by
    rintro ⟨F, N, ⟨T, hT_closed, hT_cnt, rfl⟩, hN_null, rfl⟩
    have hF_meas : LebesgueMeasurable (⋃₀ T) := by
      by_cases hT_empty : T = ∅
      · rw [hT_empty, Set.sUnion_empty]; exact LebesgueMeasurable.empty
      · have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_empty
        obtain ⟨f, hf⟩ := hT_cnt.exists_eq_range hT_ne
        rw [hf, Set.sUnion_range]
        exact LebesgueMeasurable.countable_union (fun n => (hT_closed (f n) (hf ▸ Set.mem_range_self n)).measurable)
    exact LebesgueMeasurable.union hF_meas hN_null.measurable
  tfae_finish

open Pointwise

private lemma Lebesgue_outer_measure.translate_le {d : ℕ} (E : Set (EuclideanSpace' d))
    (x : EuclideanSpace' d) : Lebesgue_outer_measure (E + {x}) ≤ Lebesgue_outer_measure E := by
  by_cases hd : d = 0
  · subst hd
    have h_eq : E + {x} = E := by
      ext y
      simp only [Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, w, hw, rfl⟩
        have hw0 : w = 0 := Subsingleton.elim w 0
        simpa [hw0] using hz
      · intro hy
        have hx0 : x = 0 := Subsingleton.elim x 0
        exact ⟨y, hy, x, rfl, by simp [hx0]⟩
    rw [h_eq]
  push Not at hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  by_cases h_top : Lebesgue_outer_measure E = ⊤
  · rw [h_top]; exact le_top
  apply EReal.le_of_forall_pos_le_add'
  intro ε hε
  obtain ⟨S, hS_cover, hS_vol⟩ :=
    Lebesgue_outer_measure.exists_cover_close hd_pos E ε hε h_top
  choose S' hS'_eq hS'_vol using fun n => Box.volume_of_translate (S n) x
  have h_cover' : E + {x} ⊆ ⋃ n, (S' n).toSet := by
    rintro y ⟨z, hz, w, hw, rfl⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (hS_cover hz)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [hS'_eq n]
    exact Set.add_mem_add hzn rfl
  calc Lebesgue_outer_measure (E + {x})
      ≤ Lebesgue_outer_measure (⋃ n, (S' n).toSet) := Lebesgue_outer_measure.mono h_cover'
    _ ≤ ∑' n, Lebesgue_outer_measure (S' n).toSet := Lebesgue_outer_measure.union_le _
    _ = ∑' n, ((S' n).volume : EReal) := by
        congr 1; ext n
        rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box]
    _ = ∑' n, ((S n).volume : EReal) := by simp_rw [hS'_vol]
    _ ≤ Lebesgue_outer_measure E + (ε : EReal) := hS_vol

private lemma Lebesgue_outer_measure.translate {d : ℕ} (E : Set (EuclideanSpace' d))
    (x : EuclideanSpace' d) : Lebesgue_outer_measure (E + {x}) = Lebesgue_outer_measure E := by
  apply le_antisymm (Lebesgue_outer_measure.translate_le E x)
  have h_eq : (E + {x}) + {-x} = E := by
    ext y
    simp only [Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨z, hz, _, rfl, rfl⟩, _, rfl, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨y + x, ⟨y, hy, x, rfl, rfl⟩, -x, rfl, by simp⟩
  have h_le := Lebesgue_outer_measure.translate_le (E + {x}) (-x)
  rwa [h_eq] at h_le

/-- Exercise 1.2.20 (Translation invariance) -/
theorem LebesgueMeasurable.translate {d:ℕ} (E: Set (EuclideanSpace' d)) (x: EuclideanSpace' d) :
    LebesgueMeasurable E ↔ LebesgueMeasurable (E + {x}) := by
  -- [Exercise solution]
  have h_one_dir : ∀ (S : Set (EuclideanSpace' d)) (v : EuclideanSpace' d),
      LebesgueMeasurable S → LebesgueMeasurable (S + {v}) := by
    intro S v hS ε hε
    obtain ⟨U, hU_open, hSU, hU_diff⟩ := hS ε hε
    let V := U + {v}
    have hV_eq : V = (fun y => y - v) ⁻¹' U := by
      ext y
      simp only [V, Set.mem_add, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, _, rfl, rfl⟩; simpa using hz
      · intro hy; exact ⟨y - v, hy, v, rfl, by simp⟩
    have hV_open : IsOpen V := by
      rw [hV_eq]
      exact hU_open.preimage (continuous_id.sub continuous_const)
    refine ⟨V, hV_open, ?_, ?_⟩
    · rintro y ⟨z, hz, _, rfl, rfl⟩
      exact Set.add_mem_add (hSU hz) rfl
    · have h_diff_eq : V \ (S + {v}) = (U \ S) + {v} := by
        ext y
        simp only [V, Set.mem_sdiff, Set.mem_add, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨z, hzU, u, hu, rfl⟩, hnot⟩
          refine ⟨z, ⟨hzU, fun hzS => hnot ⟨z, hzS, u, hu, rfl⟩⟩, u, hu, rfl⟩
        · rintro ⟨z, ⟨hzU, hzS⟩, u, hu, rfl⟩
          refine ⟨⟨z, hzU, u, hu, rfl⟩, ?_⟩
          rintro ⟨w, hwS, u', hu', h_eq⟩
          rw [hu, hu'] at h_eq
          have : w = z := add_right_cancel h_eq
          exact hzS (this ▸ hwS)
      rw [h_diff_eq, Lebesgue_outer_measure.translate]
      exact hU_diff
  constructor
  · exact h_one_dir E x
  · intro hEx
    have h_eq : (E + {x}) + {-x} = E := by
      ext y; simp only [Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨z, hz, _, rfl, rfl⟩, _, rfl, rfl⟩; simpa using hz
      · intro hy; exact ⟨y + x, ⟨y, hy, x, rfl, rfl⟩, -x, rfl, by simp⟩
    rw [← h_eq]
    exact h_one_dir (E + {x}) (-x) hEx

theorem Lebesgue_measure.translate {d:ℕ} {E: Set (EuclideanSpace' d)} (x: EuclideanSpace' d)
   (hE: LebesgueMeasurable E): Lebesgue_measure (E + {x}) = Lebesgue_measure E := by
  -- [Exercise solution]
  exact Lebesgue_outer_measure.translate E x

private lemma Lebesgue_outer_measure.image_le_of_box {d : ℕ} (hd : 0 < d)
    (f : EuclideanSpace' d → EuclideanSpace' d) {c : ℝ} (hc : 0 < c)
    (hf_box : ∀ B : Box d, Lebesgue_outer_measure (f '' B.toSet) ≤ (c : EReal) * (B.volume : EReal))
    (E : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure (f '' E) ≤ (c : EReal) * Lebesgue_outer_measure E := by
  by_cases h_top : Lebesgue_outer_measure E = ⊤
  · rw [h_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    exact le_top
  apply EReal.le_of_forall_pos_le_add'
  intro ε hε
  obtain ⟨S, hS_cover, hS_vol⟩ :=
    Lebesgue_outer_measure.exists_cover_close hd E (ε / c) (div_pos hε hc) h_top
  have h_ne_bot : Lebesgue_outer_measure E ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg E))
  have hS_summable : Summable (fun n => (S n).volume) := by
    apply summable_of_sum_range_le (fun n => Box.volume_nonneg _)
    intro N
    have h1 : (∑ n ∈ Finset.range N, ((S n).volume : EReal)) ≤ ∑' n, ((S n).volume : EReal) :=
      EReal.finset_sum_le_tsum (fun n => Box.volume_nonneg _) _
    have h2 := h1.trans hS_vol
    rw [← EReal.coe_finset_sum (fun _ _ => Box.volume_nonneg _),
        ← EReal.coe_toReal h_top h_ne_bot, ← EReal.coe_add] at h2
    exact EReal.coe_le_coe_iff.mp h2
  have h_cover : f '' E ⊆ ⋃ n, f '' (S n).toSet := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hS_cover hx)
    exact Set.mem_iUnion.mpr ⟨n, x, hxn, rfl⟩
  have h_mul_summable : Summable (fun n => c * (S n).volume) := hS_summable.mul_left c
  have h_nn : ∀ n, 0 ≤ c * (S n).volume := fun n => mul_nonneg (le_of_lt hc) (Box.volume_nonneg _)
  calc Lebesgue_outer_measure (f '' E)
      ≤ Lebesgue_outer_measure (⋃ n, f '' (S n).toSet) := Lebesgue_outer_measure.mono h_cover
    _ ≤ ∑' n, Lebesgue_outer_measure (f '' (S n).toSet) := Lebesgue_outer_measure.union_le _
    _ ≤ ∑' n, ((c * (S n).volume : ℝ) : EReal) := by
        apply EReal.tsum_le_coe_tsum_of_forall_le
          (fun n => Lebesgue_outer_measure.nonneg _) h_nn h_mul_summable
        intro n
        rw [EReal.coe_mul]
        exact hf_box (S n)
    _ = ((∑' n, c * (S n).volume : ℝ) : EReal) :=
        (EReal.coe_tsum_of_nonneg h_nn h_mul_summable).symm
    _ = (c : EReal) * ((∑' n, (S n).volume : ℝ) : EReal) := by
        rw [tsum_mul_left, EReal.coe_mul]
    _ = (c : EReal) * (∑' n, ((S n).volume : EReal)) := by
        rw [EReal.coe_tsum_of_nonneg (fun n => Box.volume_nonneg _) hS_summable]
    _ ≤ (c : EReal) * (Lebesgue_outer_measure E + ((ε / c : ℝ) : EReal)) := by
        gcongr
    _ = (c : EReal) * Lebesgue_outer_measure E + (ε : EReal) := by
        rw [← EReal.coe_toReal h_top h_ne_bot, ← EReal.coe_add, ← EReal.coe_mul, mul_add,
            mul_div_cancel₀ _ (ne_of_gt hc), EReal.coe_add, EReal.coe_mul]

private noncomputable def matrixLinMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace' d → EuclideanSpace' d :=
  fun x => WithLp.toLp 2 (Matrix.toLin' M x.ofLp)

private lemma matrixLinMap_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace' d) :
    matrixLinMap (A * B) x = matrixLinMap A (matrixLinMap B x) := by
  apply PiLp.ext
  intro i
  simp [matrixLinMap, Matrix.toLin'_mul]

private lemma boundedInterval_scale_image (c : ℝ) (hc : c ≠ 0) (I : BoundedInterval) :
    ∃ J : BoundedInterval, ((fun r => c * r) '' I.toSet) = J.toSet ∧ |J|ₗ = |c| * |I|ₗ := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · cases I with
    | Ioo a b =>
      refine ⟨BoundedInterval.Ioo (c * b) (c * a), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ioo, Set.mem_Ioo]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [lt_div_iff_of_neg hc_neg]; linarith
          · rw [div_lt_iff_of_neg hc_neg]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_neg hc_neg]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Icc a b =>
      refine ⟨BoundedInterval.Icc (c * b) (c * a), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Icc, Set.mem_Icc]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [le_div_iff_of_neg hc_neg]; linarith
          · rw [div_le_iff_of_neg hc_neg]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_neg hc_neg]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Ioc a b =>
      refine ⟨BoundedInterval.Ico (c * b) (c * a), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ioc, BoundedInterval.set_Ico, Set.mem_Ioc, Set.mem_Ico]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [lt_div_iff_of_neg hc_neg]; linarith
          · rw [div_le_iff_of_neg hc_neg]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_neg hc_neg]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Ico a b =>
      refine ⟨BoundedInterval.Ioc (c * b) (c * a), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ico, BoundedInterval.set_Ioc, Set.mem_Ico, Set.mem_Ioc]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [le_div_iff_of_neg hc_neg]; linarith
          · rw [div_lt_iff_of_neg hc_neg]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_neg hc_neg]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
  · cases I with
    | Ioo a b =>
      refine ⟨BoundedInterval.Ioo (c * a) (c * b), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ioo, Set.mem_Ioo]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [lt_div_iff₀ hc_pos]; linarith
          · rw [div_lt_iff₀ hc_pos]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_pos hc_pos]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Icc a b =>
      refine ⟨BoundedInterval.Icc (c * a) (c * b), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Icc, Set.mem_Icc]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [le_div_iff₀ hc_pos]; linarith
          · rw [div_le_iff₀ hc_pos]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_pos hc_pos]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Ioc a b =>
      refine ⟨BoundedInterval.Ioc (c * a) (c * b), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ioc, Set.mem_Ioc]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [lt_div_iff₀ hc_pos]; linarith
          · rw [div_le_iff₀ hc_pos]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_pos hc_pos]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
    | Ico a b =>
      refine ⟨BoundedInterval.Ico (c * a) (c * b), ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, BoundedInterval.set_Ico, Set.mem_Ico]
        constructor
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; constructor <;> nlinarith
        · rintro ⟨hy1, hy2⟩
          refine ⟨y / c, ⟨?_, ?_⟩, mul_div_cancel₀ y hc⟩
          · rw [le_div_iff₀ hc_pos]; linarith
          · rw [div_lt_iff₀ hc_pos]; linarith
      · simp only [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [abs_of_pos hc_pos]
        by_cases hab : a ≤ b
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
        · push Not at hab
          rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]

private lemma Lebesgue_outer_measure.matrix_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.det ≠ 0) (E : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure (matrixLinMap M '' E) = ((|M.det| : ℝ) : EReal) * Lebesgue_outer_measure E := by
  revert E
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ E : Set (EuclideanSpace' d),
      Lebesgue_outer_measure (matrixLinMap M '' E) = ((|M.det| : ℝ) : EReal) * Lebesgue_outer_measure E)
    M hM
  · -- Diagonal matrices
    intro D hD E
    have hD_ne : ∀ i : Fin d, D i ≠ 0 := by
      rw [Matrix.det_diagonal] at hD
      exact fun i => Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i)
    have hdet_pos : 0 < |(Matrix.diagonal D).det| := abs_pos.mpr hD
    by_cases hd : d = 0
    · subst hd
      have h_id : matrixLinMap (Matrix.diagonal D) = id := by
        ext x i; exact Fin.elim0 i
      have h_det1 : |(Matrix.diagonal D).det| = 1 := by simp
      rw [h_id, Set.image_id, h_det1]
      simp
    push Not at hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have h_diag_le : ∀ (D' : Fin d → ℝ), (∀ i, D' i ≠ 0) →
        ∀ S : Set (EuclideanSpace' d),
          Lebesgue_outer_measure (matrixLinMap (Matrix.diagonal D') '' S) ≤
            ((|(Matrix.diagonal D').det| : ℝ) : EReal) * Lebesgue_outer_measure S := by
      intro D' hD'_ne S
      have h_pos' : 0 < |(Matrix.diagonal D').det| :=
        abs_pos.mpr (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hD'_ne i))
      apply Lebesgue_outer_measure.image_le_of_box hd_pos (matrixLinMap (Matrix.diagonal D')) h_pos'
      intro B
      choose J hJ_eq hJ_len using fun i => boundedInterval_scale_image (D' i) (hD'_ne i) (B.side i)
      let B' : Box d := ⟨J⟩
      have hB'_eq : matrixLinMap (Matrix.diagonal D') '' B.toSet = B'.toSet := by
        ext y
        simp only [Set.mem_image, Box.mem_toSet, B']
        constructor
        · rintro ⟨x, hx, rfl⟩ i
          rw [← hJ_eq i]
          refine ⟨x i, hx i, ?_⟩
          simp [matrixLinMap, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
        · intro hy
          have h_coord : ∀ i : Fin d, ∃ x_i ∈ (B.side i).toSet, D' i * x_i = y i := by
            intro i
            have hi := hy i
            rw [← hJ_eq i] at hi
            exact hi
          choose x hx_mem hx_eq using h_coord
          refine ⟨WithLp.toLp 2 x, hx_mem, ?_⟩
          apply PiLp.ext
          intro i
          simp [matrixLinMap, Matrix.toLin'_apply, Matrix.mulVec_diagonal, hx_eq i]
      have hB'_vol : |B'|ᵥ = |(Matrix.diagonal D').det| * |B|ᵥ := by
        simp only [B', Box.volume, Matrix.det_diagonal, Finset.abs_prod]
        simp_rw [hJ_len, Finset.prod_mul_distrib]
      rw [hB'_eq, Lebesgue_outer_measure.elementary _ (IsElementary.box B'),
          IsElementary.measure_of_box, hB'_vol, EReal.coe_mul]
    apply le_antisymm (h_diag_le D hD_ne E)
    let D_inv : Fin d → ℝ := fun i => (D i)⁻¹
    have hD_inv_ne : ∀ i, D_inv i ≠ 0 := fun i => inv_ne_zero (hD_ne i)
    have h_inv_comp : ∀ x : EuclideanSpace' d,
        matrixLinMap (Matrix.diagonal D_inv) (matrixLinMap (Matrix.diagonal D) x) = x := by
      intro x
      rw [← matrixLinMap_mul]
      have h_mul : Matrix.diagonal D_inv * Matrix.diagonal D = 1 := by
        ext i j
        simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, D_inv]
        by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (hD_ne i)]
        · simp [hij]
      rw [h_mul]
      apply PiLp.ext; intro i; simp [matrixLinMap]
    have h_eq_pre : E = matrixLinMap (Matrix.diagonal D_inv) '' (matrixLinMap (Matrix.diagonal D) '' E) := by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, h_inv_comp x⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        rw [h_inv_comp y] at hxy
        exact hxy ▸ hy
    have h_le_inv := h_diag_le D_inv hD_inv_ne (matrixLinMap (Matrix.diagonal D) '' E)
    rw [← h_eq_pre] at h_le_inv
    have h_det_inv : |(Matrix.diagonal D_inv).det| = |(Matrix.diagonal D).det|⁻¹ := by
      simp only [Matrix.det_diagonal, D_inv, Finset.abs_prod, abs_inv, Finset.prod_inv_distrib]
    rw [h_det_inv] at h_le_inv
    have h_mul_le : ((|(Matrix.diagonal D).det| : ℝ) : EReal) * Lebesgue_outer_measure E ≤
        ((|(Matrix.diagonal D).det| : ℝ) : EReal) *
          (((|(Matrix.diagonal D).det|⁻¹ : ℝ) : EReal) * Lebesgue_outer_measure (matrixLinMap (Matrix.diagonal D) '' E)) :=
      mul_le_mul_of_nonneg_left h_le_inv (EReal.coe_nonneg.mpr (abs_nonneg _))
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (ne_of_gt hdet_pos), EReal.coe_one, one_mul] at h_mul_le
    exact h_mul_le
  · -- Transvection matrices
    intro t E
    rw [t.det, abs_one, EReal.coe_one, one_mul]
    have hd_pos : 0 < d := Fin.pos t.i
    have h_transvec_le : ∀ (s : Matrix.TransvectionStruct (Fin d) ℝ) (S : Set (EuclideanSpace' d)),
        Lebesgue_outer_measure (matrixLinMap s.toMatrix '' S) ≤ Lebesgue_outer_measure S := by
      intro s S
      have h_le_one : Lebesgue_outer_measure (matrixLinMap s.toMatrix '' S) ≤
          (1 : EReal) * Lebesgue_outer_measure S := by
        apply Lebesgue_outer_measure.image_le_of_box hd_pos (matrixLinMap s.toMatrix) one_pos
        intro B
        rw [EReal.coe_one, one_mul]
        by_cases hB_empty : B.toSet = ∅
        · rw [hB_empty, Set.image_empty, Lebesgue_outer_measure.of_empty]
          exact EReal.coe_nonneg.mpr (Box.volume_nonneg B)
        have hB_ne : B.toSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_empty
        have h_ab : ∀ k : Fin d, (B.side k).a ≤ (B.side k).b := fun k =>
          BoundedInterval.nonempty_implies_le (B.side k) (B.side_nonempty_of_nonempty hB_ne k)
        let ai := (B.side s.i).a
        let bi := (B.side s.i).b
        let aj := (B.side s.j).a
        let bj := (B.side s.j).b
        let Li := bi - ai
        let Lj := bj - aj
        have hLi_nn : 0 ≤ Li := sub_nonneg.mpr (h_ab s.i)
        have hLj_nn : 0 ≤ Lj := sub_nonneg.mpr (h_ab s.j)
        have hLi_len : |B.side s.i|ₗ = Li := by
          dsimp [Li, bi, ai]
          rw [BoundedInterval.length, max_eq_left (sub_nonneg.mpr (h_ab s.i))]
        have hLj_len : |B.side s.j|ₗ = Lj := by
          dsimp [Lj, bj, aj]
          rw [BoundedInterval.length, max_eq_left (sub_nonneg.mpr (h_ab s.j))]
        apply EReal.le_of_forall_pos_le_add'
        intro ε hε
        let P_other : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin d => k ≠ s.i ∧ k ≠ s.j), |B.side k|ₗ
        have hP_nn : 0 ≤ P_other := Finset.prod_nonneg (fun k _ => le_max_right _ _)
        let C_err : ℝ := |s.c| * Lj * Lj * P_other
        have hC_nn : 0 ≤ C_err := by positivity
        obtain ⟨N, hN_gt⟩ := exists_nat_gt (C_err / ε)
        have hN_pos : 0 < N := by
          by_contra h0
          have : N = 0 := by omega
          subst this
          simp only [Nat.cast_zero] at hN_gt
          have : 0 ≤ C_err / ε := div_nonneg hC_nn (le_of_lt hε)
          linarith
        let N_real : ℝ := (N : ℝ)
        have hN_real_pos : 0 < N_real := Nat.cast_pos.mpr hN_pos
        let sub_box : Fin N → Box d := fun m =>
          { side := fun k =>
              if k = s.j then BoundedInterval.Icc (aj + (m : ℝ) * Lj / N_real) (aj + ((m : ℝ) + 1) * Lj / N_real)
              else if k = s.i then
                let lo := min (s.c * (aj + (m : ℝ) * Lj / N_real)) (s.c * (aj + ((m : ℝ) + 1) * Lj / N_real))
                let hi := max (s.c * (aj + (m : ℝ) * Lj / N_real)) (s.c * (aj + ((m : ℝ) + 1) * Lj / N_real))
                BoundedInterval.Icc (ai + lo) (bi + hi)
              else B.side k }
        have h_cover_B : matrixLinMap s.toMatrix '' B.toSet ⊆ ⋃ m : Fin N, (sub_box m).toSet := by
          rintro y ⟨x, hxB, rfl⟩
          have hxj : x s.j ∈ Set.Icc aj bj := by
            simpa [BoundedInterval.set_Icc] using
              (BoundedInterval.subset_iff _ _).mp (BoundedInterval.subset_Icc (B.side s.j)) (hxB s.j)
          have hxi : x s.i ∈ Set.Icc ai bi := by
            simpa [BoundedInterval.set_Icc] using
              (BoundedInterval.subset_iff _ _).mp (BoundedInterval.subset_Icc (B.side s.i)) (hxB s.i)
          have hm_ex : ∃ m : Fin N, aj + (m : ℝ) * Lj / N_real ≤ x s.j ∧
              x s.j ≤ aj + ((m : ℝ) + 1) * Lj / N_real := by
            by_cases hLj0 : Lj = 0
            · refine ⟨⟨0, hN_pos⟩, ?_, ?_⟩ <;> simp [hLj0, aj, bj] at hxj ⊢ <;> linarith
            · have hLj_pos : 0 < Lj := lt_of_le_of_ne hLj_nn (Ne.symm hLj0)
              let t_val := (x s.j - aj) * N_real / Lj
              have ht_nn : 0 ≤ t_val :=
                div_nonneg (mul_nonneg (sub_nonneg.mpr hxj.1) (le_of_lt hN_real_pos)) hLj_nn
              have ht_le : t_val ≤ N_real := by
                dsimp [t_val]
                rw [div_le_iff₀ hLj_pos]
                have : x s.j - aj ≤ Lj := by linarith [hxj.2]
                nlinarith
              by_cases ht_eq : t_val = N_real
              · refine ⟨⟨N - 1, Nat.sub_lt hN_pos one_pos⟩, ?_, ?_⟩
                · have h_cast : ((N - 1 : ℕ) : ℝ) = N_real - 1 := by
                    rw [Nat.cast_sub hN_pos]; push_cast; rfl
                  rw [h_cast]
                  have hx_eq : x s.j = bj := by
                    have : (x s.j - aj) * N_real = N_real * Lj := by
                      have := (div_eq_iff (ne_of_gt hLj_pos)).mp ht_eq
                      linarith
                    have : x s.j - aj = Lj := mul_right_cancel₀ (ne_of_gt hN_real_pos) (by linarith)
                    linarith [show bj = aj + Lj by ring]
                  rw [hx_eq]
                  have h_le1 : N_real - 1 ≤ N_real := by linarith
                  have : (N_real - 1) * Lj / N_real ≤ Lj := by
                    rw [div_le_iff₀ hN_real_pos]; nlinarith
                  linarith [show bj = aj + Lj by ring]
                · have h_cast : ((N - 1 : ℕ) : ℝ) + 1 = N_real := by
                    rw [Nat.cast_sub hN_pos]; push_cast; ring
                  rw [h_cast]
                  have h_mul : N_real * Lj / N_real = Lj := by field_simp
                  rw [h_mul]
                  linarith [hxj.2, show bj = aj + Lj by ring]
              · have ht_lt : t_val < N_real := lt_of_le_of_ne ht_le ht_eq
                have hfl_lt : ⌊t_val⌋₊ < N := by rw [Nat.floor_lt ht_nn]; exact ht_lt
                refine ⟨⟨⌊t_val⌋₊, hfl_lt⟩, ?_, ?_⟩
                · have h1 : (⌊t_val⌋₊ : ℝ) ≤ t_val := Nat.floor_le ht_nn
                  have h_mul : (⌊t_val⌋₊ : ℝ) * Lj ≤ (x s.j - aj) * N_real := by
                    dsimp [t_val] at h1
                    have := mul_le_mul_of_nonneg_right h1 hLj_nn
                    rwa [div_mul_cancel₀ _ (ne_of_gt hLj_pos)] at this
                  have h_div : ((⟨⌊t_val⌋₊, hfl_lt⟩ : Fin N) : ℝ) * Lj / N_real ≤ x s.j - aj := by
                    change (⌊t_val⌋₊ : ℝ) * Lj / N_real ≤ x s.j - aj
                    rw [div_le_iff₀ hN_real_pos]
                    exact h_mul
                  linarith
                · have h2 : t_val < (⌊t_val⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t_val
                  have h_mul : (x s.j - aj) * N_real ≤ ((⌊t_val⌋₊ : ℝ) + 1) * Lj := by
                    dsimp [t_val] at h2
                    have := mul_le_mul_of_nonneg_right (le_of_lt h2) hLj_nn
                    rwa [div_mul_cancel₀ _ (ne_of_gt hLj_pos)] at this
                  have h_div : x s.j - aj ≤ (((⟨⌊t_val⌋₊, hfl_lt⟩ : Fin N) : ℝ) + 1) * Lj / N_real := by
                    change x s.j - aj ≤ ((⌊t_val⌋₊ : ℝ) + 1) * Lj / N_real
                    rw [le_div_iff₀ hN_real_pos]
                    exact h_mul
                  linarith
          obtain ⟨m, hm1, hm2⟩ := hm_ex
          refine Set.mem_iUnion.mpr ⟨m, fun k => ?_⟩
          have h_coord : (matrixLinMap s.toMatrix x) k =
              if k = s.i then x s.i + s.c * x s.j else x k := by
            simp only [matrixLinMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
              Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply]
            by_cases hki : k = s.i
            · subst hki
              simp only [↓reduceIte, add_mul, true_and]
              rw [Finset.sum_add_distrib]
              have h1 : ∑ x_1 : Fin d, (if s.i = x_1 then (1 : ℝ) else 0) * x x_1 = x s.i := by
                simp
              have h2 : ∑ x_1 : Fin d, (if s.j = x_1 then s.c else 0) * x x_1 = s.c * x s.j := by
                simp
              rw [h1, h2]
            · have hik : s.i ≠ k := fun h => hki h.symm
              simp [hki, hik]
          rw [h_coord]
          dsimp [sub_box]
          by_cases hkj : k = s.j
          · subst hkj
            have hji : s.j ≠ s.i := s.hij.symm
            simp only [↓reduceIte, hji, BoundedInterval.set_Icc, Set.mem_Icc]
            exact ⟨hm1, hm2⟩
          · by_cases hki : k = s.i
            · subst hki
              simp only [s.hij, ↓reduceIte, BoundedInterval.set_Icc, Set.mem_Icc]
              let u₁ := aj + (m : ℝ) * Lj / N_real
              let u₂ := aj + ((m : ℝ) + 1) * Lj / N_real
              have h_prod_bounds : min (s.c * u₁) (s.c * u₂) ≤ s.c * x s.j ∧
                  s.c * x s.j ≤ max (s.c * u₁) (s.c * u₂) := by
                rcases le_total 0 s.c with hc0 | hc0
                · have h1 : s.c * u₁ ≤ s.c * x s.j := mul_le_mul_of_nonneg_left hm1 hc0
                  have h2 : s.c * x s.j ≤ s.c * u₂ := mul_le_mul_of_nonneg_left hm2 hc0
                  exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
                · have h1 : s.c * u₂ ≤ s.c * x s.j := mul_le_mul_of_nonpos_left hm2 hc0
                  have h2 : s.c * x s.j ≤ s.c * u₁ := mul_le_mul_of_nonpos_left hm1 hc0
                  exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
              constructor <;> linarith [hxi.1, hxi.2, h_prod_bounds.1, h_prod_bounds.2]
            · simp only [hkj, hki, ↓reduceIte]
              exact hxB k
        let T : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => k ≠ s.i ∧ k ≠ s.j)
        have h_univ_split : Finset.univ = insert s.j (insert s.i T) := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, T]
          tauto
        have hj_not_mem : s.j ∉ insert s.i T := by
          simp [T, s.hij.symm]
        have hi_not_mem : s.i ∉ T := by
          simp [T]
        have h_B_vol : |B|ᵥ = Lj * Li * P_other := by
          unfold Box.volume
          rw [h_univ_split, Finset.prod_insert hj_not_mem, Finset.prod_insert hi_not_mem,
              hLj_len, hLi_len, mul_assoc]
        have h_sub_vol : ∀ m : Fin N, |sub_box m|ᵥ = (Lj / N_real) * (Li + |s.c| * (Lj / N_real)) * P_other := by
          intro m
          unfold Box.volume
          rw [h_univ_split, Finset.prod_insert hj_not_mem, Finset.prod_insert hi_not_mem]
          have h_side_j : |(sub_box m).side s.j|ₗ = Lj / N_real := by
            simp only [sub_box, ↓reduceIte, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
            have h_diff : aj + ((m : ℝ) + 1) * Lj / N_real - (aj + (m : ℝ) * Lj / N_real) = Lj / N_real := by
              ring
            rw [h_diff, max_eq_left (div_nonneg hLj_nn (le_of_lt hN_real_pos))]
          have h_side_i : |(sub_box m).side s.i|ₗ = Li + |s.c| * (Lj / N_real) := by
            simp only [sub_box, s.hij, ↓reduceIte, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
            let u₁ := aj + (m : ℝ) * Lj / N_real
            let u₂ := aj + ((m : ℝ) + 1) * Lj / N_real
            have h_max_min : max (s.c * u₁) (s.c * u₂) - min (s.c * u₁) (s.c * u₂) = |s.c| * (Lj / N_real) := by
              rw [max_sub_min_eq_abs, ← mul_sub, abs_mul]
              have hu : u₂ - u₁ = Lj / N_real := by dsimp [u₁, u₂]; ring
              rw [hu, abs_of_nonneg (div_nonneg hLj_nn (le_of_lt hN_real_pos))]
            have h_diff : (bi + max (s.c * u₁) (s.c * u₂)) - (ai + min (s.c * u₁) (s.c * u₂)) =
                Li + |s.c| * (Lj / N_real) := by
              dsimp [Li]; linarith [h_max_min]
            rw [h_diff, max_eq_left (by positivity)]
          have h_side_other : ∏ k ∈ T, |(sub_box m).side k|ₗ = P_other := by
            apply Finset.prod_congr rfl
            intro k hk
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [sub_box, hk.1, hk.2]
          rw [h_side_j, h_side_i, h_side_other, mul_assoc]
        have h_sum_vol : (∑ m : Fin N, ((sub_box m).volume : EReal)) ≤ (|B|ᵥ : EReal) + (ε : EReal) := by
          rw [← EReal.coe_finset_sum (fun _ _ => Box.volume_nonneg _), ← EReal.coe_add]
          apply EReal.coe_le_coe_iff.mpr
          simp_rw [h_sub_vol]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_B_vol]
          have h_calc : (N : ℝ) * ((Lj / N_real) * (Li + |s.c| * (Lj / N_real)) * P_other) =
              Lj * Li * P_other + C_err / N_real := by
            dsimp [N_real, C_err]
            have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
            field_simp
          rw [h_calc]
          have h_err_le : C_err / N_real ≤ ε := by
            rw [div_le_iff₀ hN_real_pos]
            have h1 : C_err < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
            linarith
          linarith
        calc Lebesgue_outer_measure (matrixLinMap s.toMatrix '' B.toSet)
            ≤ Lebesgue_outer_measure (⋃ m : Fin N, (sub_box m).toSet) :=
              Lebesgue_outer_measure.mono h_cover_B
          _ ≤ ∑ m : Fin N, Lebesgue_outer_measure (sub_box m).toSet :=
              Lebesgue_outer_measure.finite_union_le (fun m => (sub_box m).toSet)
          _ = ∑ m : Fin N, ((sub_box m).volume : EReal) := by
              congr 1; ext m
              rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box]
          _ ≤ (|B|ᵥ : EReal) + (ε : EReal) := h_sum_vol
      exact (le_trans h_le_one (by rw [one_mul]))
    apply le_antisymm (h_transvec_le t E)
    have h_inv_comp : ∀ x : EuclideanSpace' d,
        matrixLinMap t.inv.toMatrix (matrixLinMap t.toMatrix x) = x := by
      intro x
      rw [← matrixLinMap_mul, t.inv_mul]
      apply PiLp.ext; intro i; simp [matrixLinMap]
    have h_eq_pre : E = matrixLinMap t.inv.toMatrix '' (matrixLinMap t.toMatrix '' E) := by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, h_inv_comp x⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        rw [h_inv_comp y] at hxy
        exact hxy ▸ hy
    calc Lebesgue_outer_measure E
        = Lebesgue_outer_measure (matrixLinMap t.inv.toMatrix '' (matrixLinMap t.toMatrix '' E)) := by
          conv_lhs => rw [h_eq_pre]
      _ ≤ Lebesgue_outer_measure (matrixLinMap t.toMatrix '' E) :=
          h_transvec_le t.inv (matrixLinMap t.toMatrix '' E)
  · -- Product of invertible matrices
    intro A B hA hB PA PB E
    have h_img : matrixLinMap (A * B) '' E = matrixLinMap A '' (matrixLinMap B '' E) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨matrixLinMap B x, ⟨x, hx, rfl⟩, (matrixLinMap_mul A B x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, matrixLinMap_mul A B x⟩
    rw [h_img, PA, PB, Matrix.det_mul, abs_mul, EReal.coe_mul, mul_assoc]

/-- Exercise 1.2.21 (Change of variables, measurability) -/
lemma LebesgueMeasurable.linear {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d)
{E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E): LebesgueMeasurable (T '' E) := by
  -- [Exercise solution]
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j => (T (WithLp.toLp 2 (Pi.single j 1))) i
  let B : Matrix (Fin d) (Fin d) ℝ := fun i j => (T.symm (WithLp.toLp 2 (Pi.single j 1))) i
  have h_sum_apply : ∀ (f : Fin d → EuclideanSpace' d) (k : Fin d),
      (∑ j, f j) k = ∑ j, f j k := by
    intro f k
    have : ∀ s : Finset (Fin d), (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih => simp [Finset.sum_insert has, ih]
    exact this Finset.univ
  have hT_eq : ∀ x : EuclideanSpace' d, T x = matrixLinMap A x := by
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
    change ∑ j : Fin d, x j * A i j = (matrixLinMap A x) i
    rw [matrixLinMap, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB_eq : ∀ x : EuclideanSpace' d, T.symm x = matrixLinMap B x := by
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
    change ∑ j : Fin d, x j * B i j = (matrixLinMap B x) i
    rw [matrixLinMap, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hBA : B * A = 1 := by
    ext i j
    have h1 := congrArg (fun v : EuclideanSpace' d => v i) (T.symm_apply_apply (WithLp.toLp 2 (Pi.single j 1)))
    rw [hT_eq, hB_eq, ← matrixLinMap_mul] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [matrixLinMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h1
  have hA_det : A.det ≠ 0 := by
    intro h0
    have h1 : (B * A).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hBA, Matrix.det_one] at h1
    exact one_ne_zero h1
  have h_det_pos : 0 < |A.det| := abs_pos.mpr hA_det
  have hT_cont : Continuous T.symm := LinearMap.continuous_of_finiteDimensional T.symm.toLinearMap
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
    cases ε with
    | bot => exact absurd hε (not_lt.mpr bot_le)
    | top => exact ⟨1, one_pos, le_top⟩
    | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
  obtain ⟨U, hU_open, hEU, hU_diff⟩ := hE ((ε' / |A.det| : ℝ) : EReal) (EReal.coe_pos.mpr (div_pos hε'_pos h_det_pos))
  refine ⟨T '' U, ?_, Set.image_mono hEU, ?_⟩
  · have h_pre : T '' U = T.symm ⁻¹' U := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
    rw [h_pre]
    exact hU_open.preimage hT_cont
  · have h_diff_eq : (T '' U) \ (T '' E) = T '' (U \ E) := (Set.image_sdiff T.injective U E).symm
    have h_img_eq : T '' (U \ E) = matrixLinMap A '' (U \ E) := by
      ext y; simp [hT_eq]
    rw [h_diff_eq, h_img_eq, Lebesgue_outer_measure.matrix_det A hA_det (U \ E)]
    calc ((|A.det| : ℝ) : EReal) * Lebesgue_outer_measure (U \ E)
        ≤ ((|A.det| : ℝ) : EReal) * ((ε' / |A.det| : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hU_diff (EReal.coe_nonneg.mpr (le_of_lt h_det_pos))
      _ = (ε' : EReal) := by
          rw [← EReal.coe_mul, mul_div_cancel₀ _ (ne_of_gt h_det_pos)]
      _ ≤ ε := hε'_le

/-- Exercise 1.2.21 (Change of variables, the measure scales by the determinant) -/
lemma Lebesgue_measure.linear {d:ℕ} (A: Matrix (Fin d) (Fin d) ℝ) [Invertible A]
 {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E): Lebesgue_measure (A.linear_equiv '' E) = |A.det| * Lebesgue_measure E := by
  -- [Exercise solution]
  have _ := hE
  have hA_det : A.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse (Matrix.inv_mul_of_invertible A)
  have h_eq : A.linear_equiv '' E = matrixLinMap A '' E := rfl
  unfold Lebesgue_measure
  rw [h_eq]
  exact Lebesgue_outer_measure.matrix_det A hA_det E

/-- Exercise 1.2.22(i) (Outer measure product bound) -/
theorem Lebesgue_outer_measure.prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  : Lebesgue_outer_measure (EuclideanSpace'.prod E₁ E₂) ≤ Lebesgue_outer_measure E₁ * Lebesgue_outer_measure E₂ := by
  -- [Exercise solution]
  by_cases hE₁_empty : E₁ = ∅
  · subst hE₁_empty
    have h_eq : EuclideanSpace'.prod (∅ : Set (EuclideanSpace' d₁)) E₂ = ∅ := by
      ext x; simp [EuclideanSpace'.prod]
    rw [h_eq, Lebesgue_outer_measure.of_empty, Lebesgue_outer_measure.of_empty, zero_mul]
  by_cases hE₂_empty : E₂ = ∅
  · subst hE₂_empty
    have h_eq : EuclideanSpace'.prod E₁ (∅ : Set (EuclideanSpace' d₂)) = ∅ := by
      ext x; simp [EuclideanSpace'.prod]
    rw [h_eq, Lebesgue_outer_measure.of_empty, Lebesgue_outer_measure.of_empty, mul_zero]
  have hE₁_ne : E₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hE₁_empty
  have hE₂_ne : E₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hE₂_empty
  by_cases hd₁ : d₁ = 0
  · subst hd₁
    have hE₁_univ : E₁ = (Box.unit_cube 0).toSet := by
      ext x
      constructor
      · intro _ i; exact i.elim0
      · intro _
        obtain ⟨y, hy⟩ := hE₁_ne
        have hxy : x = y := PiLp.ext fun i => i.elim0
        rwa [hxy]
    have hE₁_meas : Lebesgue_outer_measure E₁ = 1 := by
      rw [hE₁_univ, Lebesgue_outer_measure.elementary _ (IsElementary.box _),
          IsElementary.measure_of_box]
      simp [Box.volume, Box.unit_cube]
    rw [hE₁_meas, one_mul]
    unfold Lebesgue_outer_measure
    apply le_sInf
    intro V hV
    obtain ⟨X, S, hS_cov, rfl⟩ := hV
    apply sInf_le
    refine ⟨X, fun n => (Box.unit_cube 0).prod (S n), ?_, ?_⟩
    · rintro x ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (hS_cov hz)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [← Box.prod_toSet]
      refine ⟨(y, z), ⟨?_, hzn⟩, rfl⟩
      rw [← hE₁_univ]; exact hy
    · congr 1; ext n
      rw [Box.volume_prod]
      have hunit : |Box.unit_cube 0|ᵥ = 1 := by simp [Box.volume, Box.unit_cube]
      rw [hunit, one_mul]
  by_cases hd₂ : d₂ = 0
  · subst hd₂
    have hE₂_univ : E₂ = (Box.unit_cube 0).toSet := by
      ext x
      constructor
      · intro _ i; exact i.elim0
      · intro _
        obtain ⟨y, hy⟩ := hE₂_ne
        have hxy : x = y := PiLp.ext fun i => i.elim0
        rwa [hxy]
    have hE₂_meas : Lebesgue_outer_measure E₂ = 1 := by
      rw [hE₂_univ, Lebesgue_outer_measure.elementary _ (IsElementary.box _),
          IsElementary.measure_of_box]
      simp [Box.volume, Box.unit_cube]
    rw [hE₂_meas, mul_one]
    unfold Lebesgue_outer_measure
    apply le_sInf
    intro V hV
    obtain ⟨X, S, hS_cov, rfl⟩ := hV
    apply sInf_le
    refine ⟨X, fun n => (S n).prod (Box.unit_cube 0), ?_, ?_⟩
    · rintro x ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp (hS_cov hy)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [← Box.prod_toSet]
      refine ⟨(y, z), ⟨hyn, ?_⟩, rfl⟩
      rw [← hE₂_univ]; exact hz
    · congr 1; ext n
      rw [Box.volume_prod]
      have hunit : |Box.unit_cube 0|ᵥ = 1 := by simp [Box.volume, Box.unit_cube]
      rw [hunit, mul_one]
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁
  have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero hd₂
  have h_fin : ∀ {S₁ : Set (EuclideanSpace' d₁)} {S₂ : Set (EuclideanSpace' d₂)},
      Lebesgue_outer_measure S₁ ≠ ⊤ → Lebesgue_outer_measure S₂ ≠ ⊤ →
      Lebesgue_outer_measure (EuclideanSpace'.prod S₁ S₂) ≤
        Lebesgue_outer_measure S₁ * Lebesgue_outer_measure S₂ := by
    intro S₁ S₂ hS₁_fin hS₂_fin
    have h_ne_bot₁ : Lebesgue_outer_measure S₁ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S₁)
    have h_ne_bot₂ : Lebesgue_outer_measure S₂ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S₂)
    let r₁ := (Lebesgue_outer_measure S₁).toReal
    let r₂ := (Lebesgue_outer_measure S₂).toReal
    have hr₁_eq : (r₁ : EReal) = Lebesgue_outer_measure S₁ := EReal.coe_toReal hS₁_fin h_ne_bot₁
    have hr₂_eq : (r₂ : EReal) = Lebesgue_outer_measure S₂ := EReal.coe_toReal hS₂_fin h_ne_bot₂
    have hr₁_nn : 0 ≤ r₁ := EReal.coe_nonneg.mp (hr₁_eq.symm ▸ Lebesgue_outer_measure.nonneg S₁)
    have hr₂_nn : 0 ≤ r₂ := EReal.coe_nonneg.mp (hr₂_eq.symm ▸ Lebesgue_outer_measure.nonneg S₂)
    rw [← hr₁_eq, ← hr₂_eq, ← EReal.coe_mul]
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    let δ : ℝ := min 1 (ε / (r₁ + r₂ + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le_div : δ ≤ ε / (r₁ + r₂ + 1) := min_le_right _ _
    obtain ⟨B₁, hB₁_cov, hB₁_sum⟩ := Lebesgue_outer_measure.exists_cover_close hd₁_pos S₁ δ hδ_pos hS₁_fin
    obtain ⟨B₂, hB₂_cov, hB₂_sum⟩ := Lebesgue_outer_measure.exists_cover_close hd₂_pos S₂ δ hδ_pos hS₂_fin
    let B : ℕ → Box (d₁ + d₂) := fun k => (B₁ (Nat.unpair k).1).prod (B₂ (Nat.unpair k).2)
    have hB_cov : EuclideanSpace'.prod S₁ S₂ ⊆ ⋃ k, (B k).toSet := by
      rintro x ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp (hB₁_cov hy)
      obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp (hB₂_cov hz)
      refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
      simp only [B, Nat.unpair_pair, ← Box.prod_toSet]
      exact ⟨(y, z), ⟨hyn, hzm⟩, rfl⟩
    have h_le_sum : Lebesgue_outer_measure (EuclideanSpace'.prod S₁ S₂) ≤ ∑' k, (B k).volume.toEReal :=
      Lebesgue_outer_measure.le_of_nat_cover (Nat.add_pos_left hd₁_pos d₂) _ B hB_cov
    have h_sum_eq : ∑' k, (B k).volume.toEReal =
        (∑' n, (B₁ n).volume.toEReal) * (∑' m, (B₂ m).volume.toEReal) := by
      rw [EReal.tsum_eq_coe_ennreal (fun k => EReal.coe_nonneg.mpr (Box.volume_nonneg _)),
          EReal.tsum_eq_coe_ennreal (fun n => EReal.coe_nonneg.mpr (Box.volume_nonneg _)),
          EReal.tsum_eq_coe_ennreal (fun m => EReal.coe_nonneg.mpr (Box.volume_nonneg _)),
          ← EReal.coe_ennreal_mul]
      congr 1
      have h_pair_eq : (∑' k : ℕ, ((B k).volume.toEReal).toENNReal) =
          ∑' p : ℕ × ℕ, ((B₁ p.1).volume.toEReal).toENNReal * ((B₂ p.2).volume.toEReal).toENNReal := by
        rw [← Equiv.tsum_eq Nat.pairEquiv]
        refine tsum_congr fun p => ?_
        change ((B (Nat.pair p.1 p.2)).volume.toEReal).toENNReal =
          ((B₁ p.1).volume.toEReal).toENNReal * ((B₂ p.2).volume.toEReal).toENNReal
        simp only [B, Nat.unpair_pair, Box.volume_prod, EReal.coe_mul]
        exact EReal.toENNReal_mul (EReal.coe_nonneg.mpr (Box.volume_nonneg _))
      rw [h_pair_eq, tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have h_prod_le : (∑' n, (B₁ n).volume.toEReal) * (∑' m, (B₂ m).volume.toEReal) ≤
        ((r₁ + δ : ℝ) : EReal) * ((r₂ + δ : ℝ) : EReal) := by
      have h1 : ∑' n, (B₁ n).volume.toEReal ≤ ((r₁ + δ : ℝ) : EReal) := by
        rw [EReal.coe_add, hr₁_eq]; exact hB₁_sum
      have h2 : ∑' m, (B₂ m).volume.toEReal ≤ ((r₂ + δ : ℝ) : EReal) := by
        rw [EReal.coe_add, hr₂_eq]; exact hB₂_sum
      have hn1 : 0 ≤ ∑' m, (B₂ m).volume.toEReal := tsum_nonneg fun m => EReal.coe_nonneg.mpr (Box.volume_nonneg _)
      have hn2 : 0 ≤ ((r₁ + δ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by linarith)
      exact mul_le_mul h1 h2 hn1 hn2
    refine h_le_sum.trans ((le_of_eq h_sum_eq).trans (h_prod_le.trans ?_))
    rw [← EReal.coe_mul, ← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    have h_err : δ * (r₁ + r₂ + δ) ≤ ε := by
      have h1 : δ * (r₁ + r₂ + δ) ≤ δ * (r₁ + r₂ + 1) := by nlinarith
      have h2 : δ * (r₁ + r₂ + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_le_div
      linarith
    nlinarith
  by_cases h1_top : Lebesgue_outer_measure E₁ = ⊤
  · by_cases h2_zero : Lebesgue_outer_measure E₂ = 0
    · rw [h1_top, h2_zero, mul_zero]
      let K : ℕ → Box d₁ := fun n => { side := fun _ => BoundedInterval.Icc (-(n : ℝ)) (n : ℝ) }
      have h_cov : E₁ = ⋃ n : ℕ, E₁ ∩ (K n).toSet := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hd₁_pos⟩, Finset.mem_univ _⟩ fun i => |x i|)
        refine ⟨N, hx, fun i => ?_⟩
        have hi : |x i| < (N : ℝ) := lt_of_le_of_lt
          (Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)) hN
        simp only [K, BoundedInterval.set_Icc, Set.mem_Icc]
        exact (abs_le.mp (le_of_lt hi))
      have h_prod_eq : EuclideanSpace'.prod E₁ E₂ = ⋃ n : ℕ, EuclideanSpace'.prod (E₁ ∩ (K n).toSet) E₂ := by
        conv_lhs => rw [h_cov]
        ext x
        simp only [EuclideanSpace'.prod, Set.mem_iUnion, Set.mem_image, Set.mem_prod]
        constructor
        · rintro ⟨⟨y, z⟩, ⟨⟨n, hy⟩, hz⟩, rfl⟩
          exact ⟨n, (y, z), ⟨hy, hz⟩, rfl⟩
        · rintro ⟨n, ⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
          exact ⟨(y, z), ⟨⟨n, hy⟩, hz⟩, rfl⟩
      rw [h_prod_eq]
      refine (Lebesgue_outer_measure.union_le _).trans ?_
      have h_each : ∀ n, Lebesgue_outer_measure (EuclideanSpace'.prod (E₁ ∩ (K n).toSet) E₂) = 0 := by
        intro n
        apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
        have hK_fin : Lebesgue_outer_measure (E₁ ∩ (K n).toSet) ≠ ⊤ := by
          have h_le := Lebesgue_outer_measure.mono (Set.inter_subset_right : E₁ ∩ (K n).toSet ⊆ (K n).toSet)
          rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box] at h_le
          exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h_le
        have h2_fin : Lebesgue_outer_measure E₂ ≠ ⊤ := by rw [h2_zero]; exact EReal.coe_ne_top 0
        have hle := h_fin hK_fin h2_fin
        rwa [h2_zero, mul_zero] at hle
      simp_rw [h_each, tsum_zero]
      exact le_rfl
    · have h2_pos : 0 < Lebesgue_outer_measure E₂ :=
        lt_of_le_of_ne (Lebesgue_outer_measure.nonneg _) (Ne.symm h2_zero)
      rw [h1_top, EReal.top_mul_of_pos h2_pos]
      exact le_top
  · by_cases h2_top : Lebesgue_outer_measure E₂ = ⊤
    · by_cases h1_zero : Lebesgue_outer_measure E₁ = 0
      · rw [h1_zero, h2_top, zero_mul]
        let K : ℕ → Box d₂ := fun n => { side := fun _ => BoundedInterval.Icc (-(n : ℝ)) (n : ℝ) }
        have h_cov : E₂ = ⋃ n : ℕ, E₂ ∩ (K n).toSet := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_inter_iff]
          refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hd₂_pos⟩, Finset.mem_univ _⟩ fun i => |x i|)
          refine ⟨N, hx, fun i => ?_⟩
          have hi : |x i| < (N : ℝ) := lt_of_le_of_lt
            (Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)) hN
          simp only [K, BoundedInterval.set_Icc, Set.mem_Icc]
          exact (abs_le.mp (le_of_lt hi))
        have h_prod_eq : EuclideanSpace'.prod E₁ E₂ = ⋃ n : ℕ, EuclideanSpace'.prod E₁ (E₂ ∩ (K n).toSet) := by
          conv_lhs => rw [h_cov]
          ext x
          simp only [EuclideanSpace'.prod, Set.mem_iUnion, Set.mem_image, Set.mem_prod]
          constructor
          · rintro ⟨⟨y, z⟩, ⟨hy, ⟨n, hz⟩⟩, rfl⟩
            exact ⟨n, (y, z), ⟨hy, hz⟩, rfl⟩
          · rintro ⟨n, ⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
            exact ⟨(y, z), ⟨hy, ⟨n, hz⟩⟩, rfl⟩
        rw [h_prod_eq]
        refine (Lebesgue_outer_measure.union_le _).trans ?_
        have h_each : ∀ n, Lebesgue_outer_measure (EuclideanSpace'.prod E₁ (E₂ ∩ (K n).toSet)) = 0 := by
          intro n
          apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
          have hK_fin : Lebesgue_outer_measure (E₂ ∩ (K n).toSet) ≠ ⊤ := by
            have h_le := Lebesgue_outer_measure.mono (Set.inter_subset_right : E₂ ∩ (K n).toSet ⊆ (K n).toSet)
            rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box] at h_le
            exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h_le
          have h1_fin : Lebesgue_outer_measure E₁ ≠ ⊤ := by rw [h1_zero]; exact EReal.coe_ne_top 0
          have hle := h_fin h1_fin hK_fin
          rwa [h1_zero, zero_mul] at hle
        simp_rw [h_each, tsum_zero]
        exact le_rfl
      · have h1_pos : 0 < Lebesgue_outer_measure E₁ :=
          lt_of_le_of_ne (Lebesgue_outer_measure.nonneg _) (Ne.symm h1_zero)
        rw [h2_top, EReal.mul_top_of_pos h1_pos]
        exact le_top
    · exact h_fin h1_top h2_top

/-- Exercise 1.2.22(ii) (Measurability of product) -/
theorem LebesgueMeasurable.prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: LebesgueMeasurable E₁) (hE₂: LebesgueMeasurable E₂) : LebesgueMeasurable (EuclideanSpace'.prod E₁ E₂) := by
  -- [Exercise solution]
  obtain ⟨F₁, N₁, hF₁_gdelta, hN₁_null, rfl⟩ := LebesgueMeasurable.exists_Gδ_sdiff_null hE₁
  obtain ⟨F₂, N₂, hF₂_gdelta, hN₂_null, rfl⟩ := LebesgueMeasurable.exists_Gδ_sdiff_null hE₂
  have h_gdelta_seq : ∀ {d : ℕ} {F : Set (EuclideanSpace' d)}, IsGδ F →
      ∃ U : ℕ → Set (EuclideanSpace' d), (∀ n, IsOpen (U n)) ∧ F = ⋂ n, U n := by
    intro d F ⟨S, hS_open, hS_cnt, hF_eq⟩
    by_cases hS_emp : S = ∅
    · refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, ?_⟩
      rw [hF_eq, hS_emp, Set.sInter_empty, Set.iInter_const]
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS_emp
      obtain ⟨f, hf_range⟩ := hS_cnt.exists_eq_range hS_ne
      refine ⟨f, fun n => hS_open _ (hf_range ▸ Set.mem_range_self n), ?_⟩
      rw [hF_eq, hf_range, Set.sInter_range]
  obtain ⟨U₁, hU₁_open, rfl⟩ := h_gdelta_seq hF₁_gdelta
  obtain ⟨U₂, hU₂_open, rfl⟩ := h_gdelta_seq hF₂_gdelta
  have h_prod_eq : EuclideanSpace'.prod ((⋂ n, U₁ n) \ N₁) ((⋂ n, U₂ n) \ N₂) =
      (⋂ n : ℕ, EuclideanSpace'.prod (U₁ n) (U₂ n)) \
        (EuclideanSpace'.prod N₁ Set.univ ∪ EuclideanSpace'.prod Set.univ N₂) := by
    ext x
    simp only [EuclideanSpace'.prod, Set.mem_image, Set.mem_prod, Set.mem_sdiff, Set.mem_iInter,
      Set.mem_union, Set.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨⟨y, z⟩, ⟨⟨hyU, hyN⟩, ⟨hzU, hzN⟩⟩, rfl⟩
      refine ⟨fun n => ⟨(y, z), ⟨hyU n, hzU n⟩, rfl⟩, ?_⟩
      rintro (⟨⟨y', z'⟩, hy', heq⟩ | ⟨⟨y', z'⟩, hz', heq⟩)
      · have h_eq := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
        obtain ⟨rfl, rfl⟩ := h_eq
        exact hyN hy'
      · have h_eq := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
        obtain ⟨rfl, rfl⟩ := h_eq
        exact hzN hz'
    · rintro ⟨hxU, hxnot⟩
      obtain ⟨⟨y, z⟩, hx_eq⟩ : ∃ p : EuclideanSpace' d₁ × EuclideanSpace' d₂,
          (EuclideanSpace'.prod_equiv d₁ d₂).symm p = x :=
        ⟨EuclideanSpace'.prod_equiv d₁ d₂ x, (EuclideanSpace'.prod_equiv d₁ d₂).left_inv x⟩
      refine ⟨(y, z), ⟨⟨fun n => ?_, fun hyN => ?_⟩, ⟨fun n => ?_, fun hzN => ?_⟩⟩, hx_eq⟩
      · obtain ⟨⟨y', z'⟩, ⟨hy', _⟩, heq⟩ := hxU n
        have := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective (heq.trans hx_eq.symm)
        obtain ⟨rfl, rfl⟩ := this; exact hy'
      · exact hxnot (Or.inl ⟨(y, z), hyN, hx_eq⟩)
      · obtain ⟨⟨y', z'⟩, ⟨_, hz'⟩, heq⟩ := hxU n
        have := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective (heq.trans hx_eq.symm)
        obtain ⟨rfl, rfl⟩ := this; exact hz'
      · exact hxnot (Or.inr ⟨(y, z), hzN, hx_eq⟩)
  let L : EuclideanSpace' (d₁ + d₂) →ₗ[ℝ] EuclideanSpace' d₁ × EuclideanSpace' d₂ := {
    toFun := EuclideanSpace'.prod_equiv d₁ d₂
    map_add' := fun x y => by ext i <;> simp [EuclideanSpace'.prod_equiv]
    map_smul' := fun c x => by ext i <;> simp [EuclideanSpace'.prod_equiv]
  }
  have hL_cont : Continuous (EuclideanSpace'.prod_equiv d₁ d₂) := L.continuous_of_finiteDimensional
  have h_open_prod : ∀ n, IsOpen (EuclideanSpace'.prod (U₁ n) (U₂ n)) := by
    intro n
    have h_pre : EuclideanSpace'.prod (U₁ n) (U₂ n) =
        (EuclideanSpace'.prod_equiv d₁ d₂) ⁻¹' ((U₁ n) ×ˢ (U₂ n)) := by
      ext x
      simp only [EuclideanSpace'.prod, Set.mem_image, Set.mem_preimage, Set.mem_prod]
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨EuclideanSpace'.prod_equiv d₁ d₂ x, hx, (EuclideanSpace'.prod_equiv d₁ d₂).left_inv x⟩
    rw [h_pre]
    exact (hU₁_open n).prod (hU₂_open n) |>.preimage hL_cont
  have h_open_meas : ∀ (V : Set (EuclideanSpace' (d₁ + d₂))), IsOpen V → LebesgueMeasurable V := by
    intro V hV ε hε
    exact ⟨V, hV, Set.Subset.rfl, by simp [Lebesgue_outer_measure.of_empty, le_of_lt hε]⟩
  have h_gdelta_meas : LebesgueMeasurable (⋂ n : ℕ, EuclideanSpace'.prod (U₁ n) (U₂ n)) :=
    LebesgueMeasurable.countable_inter (fun n => h_open_meas _ (h_open_prod n))
  have h_null1 : IsNull (EuclideanSpace'.prod N₁ (Set.univ : Set (EuclideanSpace' d₂))) := by
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (EuclideanSpace'.prod N₁ Set.univ)
        ≤ Lebesgue_outer_measure N₁ * Lebesgue_outer_measure (Set.univ : Set (EuclideanSpace' d₂)) :=
          Lebesgue_outer_measure.prod
      _ = 0 * Lebesgue_outer_measure (Set.univ : Set (EuclideanSpace' d₂)) := by rw [hN₁_null]
      _ = 0 := zero_mul _
  have h_null2 : IsNull (EuclideanSpace'.prod (Set.univ : Set (EuclideanSpace' d₁)) N₂) := by
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (EuclideanSpace'.prod Set.univ N₂)
        ≤ Lebesgue_outer_measure (Set.univ : Set (EuclideanSpace' d₁)) * Lebesgue_outer_measure N₂ :=
          Lebesgue_outer_measure.prod
      _ = Lebesgue_outer_measure (Set.univ : Set (EuclideanSpace' d₁)) * 0 := by rw [hN₂_null]
      _ = 0 := mul_zero _
  have h_null_union : IsNull (EuclideanSpace'.prod N₁ Set.univ ∪ EuclideanSpace'.prod Set.univ N₂) := by
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (EuclideanSpace'.prod N₁ Set.univ ∪ EuclideanSpace'.prod Set.univ N₂)
        ≤ Lebesgue_outer_measure (EuclideanSpace'.prod N₁ Set.univ) +
            Lebesgue_outer_measure (EuclideanSpace'.prod Set.univ N₂) :=
          Lebesgue_outer_measure.union_le_add _ _
      _ = 0 + 0 := by rw [h_null1, h_null2]
      _ = 0 := add_zero 0
  rw [h_prod_eq]
  exact LebesgueMeasurable.sdiff h_gdelta_meas h_null_union.measurable

/-- Exercise 1.2.22(ii') (Product measure formula) -/
theorem Lebesgue_measure.prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: LebesgueMeasurable E₁) (hE₂: LebesgueMeasurable E₂)
  : Lebesgue_measure (EuclideanSpace'.prod E₁ E₂) = Lebesgue_measure E₁ * Lebesgue_measure E₂ := by
  -- [Exercise solution]
  by_cases h1_zero : Lebesgue_measure E₁ = 0
  · rw [h1_zero, zero_mul]
    unfold Lebesgue_measure at h1_zero ⊢
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (EuclideanSpace'.prod E₁ E₂)
        ≤ Lebesgue_outer_measure E₁ * Lebesgue_outer_measure E₂ := Lebesgue_outer_measure.prod
      _ = 0 * Lebesgue_outer_measure E₂ := by rw [h1_zero]
      _ = 0 := zero_mul _
  by_cases h2_zero : Lebesgue_measure E₂ = 0
  · rw [h2_zero, mul_zero]
    unfold Lebesgue_measure at h2_zero ⊢
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (EuclideanSpace'.prod E₁ E₂)
        ≤ Lebesgue_outer_measure E₁ * Lebesgue_outer_measure E₂ := Lebesgue_outer_measure.prod
      _ = Lebesgue_outer_measure E₁ * 0 := by rw [h2_zero]
      _ = 0 := mul_zero _
  have h_bounded : ∀ {B₁ : Box d₁} {B₂ : Box d₂} {S₁ : Set (EuclideanSpace' d₁)} {S₂ : Set (EuclideanSpace' d₂)},
      LebesgueMeasurable S₁ → LebesgueMeasurable S₂ → S₁ ⊆ B₁.toSet → S₂ ⊆ B₂.toSet →
      Lebesgue_measure (EuclideanSpace'.prod S₁ S₂) = Lebesgue_measure S₁ * Lebesgue_measure S₂ := by
    intro B₁ B₂ S₁ S₂ hS₁ hS₂ hsub₁ hsub₂
    have hB₁_meas := IsElementary.measurable (IsElementary.box B₁)
    have hB₂_meas := IsElementary.measurable (IsElementary.box B₂)
    have hD₁ := hB₁_meas.sdiff hS₁
    have hD₂ := hB₂_meas.sdiff hS₂
    have hP₀ := LebesgueMeasurable.prod hS₁ hS₂
    have hP₁ := LebesgueMeasurable.prod hD₁ hB₂_meas
    have hP₂ := LebesgueMeasurable.prod hS₁ hD₂
    have h_part : EuclideanSpace'.prod B₁.toSet B₂.toSet =
        (EuclideanSpace'.prod S₁ S₂ ∪ EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) ∪
          EuclideanSpace'.prod S₁ (B₂.toSet \ S₂) := by
      ext x
      simp only [EuclideanSpace'.prod, Set.mem_union, Set.mem_image, Set.mem_prod, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨y, z⟩, ⟨hyB, hzB⟩, rfl⟩
        by_cases hyS : y ∈ S₁
        · by_cases hzS : z ∈ S₂
          · exact Or.inl (Or.inl ⟨(y, z), ⟨hyS, hzS⟩, rfl⟩)
          · exact Or.inr ⟨(y, z), ⟨hyS, hzB, hzS⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨(y, z), ⟨⟨hyB, hyS⟩, hzB⟩, rfl⟩)
      · rintro ((⟨⟨y, z⟩, ⟨hyS, hzS⟩, rfl⟩ | ⟨⟨y, z⟩, ⟨⟨hyB, _⟩, hzB⟩, rfl⟩) | ⟨⟨y, z⟩, ⟨hyS, ⟨hzB, _⟩⟩, rfl⟩)
        · exact ⟨(y, z), ⟨hsub₁ hyS, hsub₂ hzS⟩, rfl⟩
        · exact ⟨(y, z), ⟨hyB, hzB⟩, rfl⟩
        · exact ⟨(y, z), ⟨hsub₁ hyS, hzB⟩, rfl⟩
    have h_disj01 : EuclideanSpace'.prod S₁ S₂ ∩ EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet = ∅ := by
      ext x
      simp only [EuclideanSpace'.prod, Set.mem_inter_iff, Set.mem_image, Set.mem_prod,
        Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨⟨y, z⟩, ⟨hyS, _⟩, rfl⟩ ⟨⟨y', z'⟩, ⟨⟨_, hy'S⟩, _⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
      exact hy'S hyS
    have h_disj012 : (EuclideanSpace'.prod S₁ S₂ ∪ EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) ∩
        EuclideanSpace'.prod S₁ (B₂.toSet \ S₂) = ∅ := by
      ext x
      simp only [EuclideanSpace'.prod, Set.mem_inter_iff, Set.mem_union, Set.mem_image,
        Set.mem_prod, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (⟨⟨y, z⟩, ⟨_, hzS⟩, rfl⟩ | ⟨⟨y, z⟩, ⟨⟨_, hyS⟩, _⟩, rfl⟩) ⟨⟨y', z'⟩, ⟨hy'S, ⟨_, hz'S⟩⟩, heq⟩
      · obtain ⟨rfl, rfl⟩ := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
        exact hz'S hzS
      · obtain ⟨rfl, rfl⟩ := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
        exact hyS hy'S
    have h_m_part : Lebesgue_measure (EuclideanSpace'.prod B₁.toSet B₂.toSet) =
        Lebesgue_measure (EuclideanSpace'.prod S₁ S₂) +
          Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) +
          Lebesgue_measure (EuclideanSpace'.prod S₁ (B₂.toSet \ S₂)) := by
      rw [h_part, Lebesgue_measure.union (LebesgueMeasurable.union hP₀ hP₁) hP₂ h_disj012,
          Lebesgue_measure.union hP₀ hP₁ h_disj01]
    have h_m_box : Lebesgue_measure (EuclideanSpace'.prod B₁.toSet B₂.toSet) =
        Lebesgue_measure B₁.toSet * Lebesgue_measure B₂.toSet := by
      unfold Lebesgue_measure
      rw [Box.prod_toSet, Lebesgue_outer_measure.elementary _ (IsElementary.box (B₁.prod B₂)),
          Lebesgue_outer_measure.elementary _ (IsElementary.box B₁),
          Lebesgue_outer_measure.elementary _ (IsElementary.box B₂),
          IsElementary.measure_of_box, IsElementary.measure_of_box, IsElementary.measure_of_box,
          Box.volume_prod, EReal.coe_mul]
    have h_B₁_eq : Lebesgue_measure B₁.toSet = Lebesgue_measure S₁ + Lebesgue_measure (B₁.toSet \ S₁) := by
      conv_lhs => rw [(Set.union_sdiff_cancel hsub₁).symm]
      exact Lebesgue_measure.union hS₁ hD₁ (by ext x; simp)
    have h_B₂_eq : Lebesgue_measure B₂.toSet = Lebesgue_measure S₂ + Lebesgue_measure (B₂.toSet \ S₂) := by
      conv_lhs => rw [(Set.union_sdiff_cancel hsub₂).symm]
      exact Lebesgue_measure.union hS₂ hD₂ (by ext x; simp)
    have h_ne_bot_all : ∀ {d : ℕ} (S : Set (EuclideanSpace' d)), Lebesgue_outer_measure S ≠ ⊥ :=
      fun S => ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S)
    have h_mul_ne_top : ∀ {a b : EReal}, 0 ≤ a → a ≠ ⊤ → 0 ≤ b → b ≠ ⊤ → a * b ≠ ⊤ := by
      intro a b ha hat hb hbt
      rw [← EReal.coe_toReal hat (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) ha),
          ← EReal.coe_toReal hbt (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hb), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    have h_fin_B₁ : Lebesgue_measure B₁.toSet ≠ ⊤ := by
      change Lebesgue_outer_measure B₁.toSet ≠ ⊤
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₁)]
      exact EReal.coe_ne_top _
    have h_fin_B₂ : Lebesgue_measure B₂.toSet ≠ ⊤ := by
      change Lebesgue_outer_measure B₂.toSet ≠ ⊤
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₂)]
      exact EReal.coe_ne_top _
    have h_fin_S₁ : Lebesgue_measure S₁ ≠ ⊤ := ne_top_of_le_ne_top h_fin_B₁ (Lebesgue_outer_measure.mono hsub₁)
    have h_fin_D₁ : Lebesgue_measure (B₁.toSet \ S₁) ≠ ⊤ := ne_top_of_le_ne_top h_fin_B₁ (Lebesgue_outer_measure.mono Set.sdiff_subset)
    have h_fin_S₂ : Lebesgue_measure S₂ ≠ ⊤ := ne_top_of_le_ne_top h_fin_B₂ (Lebesgue_outer_measure.mono hsub₂)
    have h_fin_D₂ : Lebesgue_measure (B₂.toSet \ S₂) ≠ ⊤ := ne_top_of_le_ne_top h_fin_B₂ (Lebesgue_outer_measure.mono Set.sdiff_subset)
    have h_fin_P₀ : Lebesgue_measure (EuclideanSpace'.prod S₁ S₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_S₁ (Lebesgue_outer_measure.nonneg _) h_fin_S₂)
        Lebesgue_outer_measure.prod
    have h_fin_P₁ : Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) ≠ ⊤ :=
      ne_top_of_le_ne_top (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_D₁ (Lebesgue_outer_measure.nonneg _) h_fin_B₂)
        Lebesgue_outer_measure.prod
    have h_fin_P₂ : Lebesgue_measure (EuclideanSpace'.prod S₁ (B₂.toSet \ S₂)) ≠ ⊤ :=
      ne_top_of_le_ne_top (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_S₁ (Lebesgue_outer_measure.nonneg _) h_fin_D₂)
        Lebesgue_outer_measure.prod
    have hr_B₁ : (Lebesgue_measure B₁.toSet).toReal = (Lebesgue_measure S₁).toReal + (Lebesgue_measure (B₁.toSet \ S₁)).toReal := by
      have := congrArg EReal.toReal h_B₁_eq
      rwa [EReal.toReal_add h_fin_S₁ (h_ne_bot_all _) h_fin_D₁ (h_ne_bot_all _)] at this
    have hr_B₂ : (Lebesgue_measure B₂.toSet).toReal = (Lebesgue_measure S₂).toReal + (Lebesgue_measure (B₂.toSet \ S₂)).toReal := by
      have := congrArg EReal.toReal h_B₂_eq
      rwa [EReal.toReal_add h_fin_S₂ (h_ne_bot_all _) h_fin_D₂ (h_ne_bot_all _)] at this
    have hr_part : (Lebesgue_measure (EuclideanSpace'.prod B₁.toSet B₂.toSet)).toReal =
        (Lebesgue_measure (EuclideanSpace'.prod S₁ S₂)).toReal +
          (Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet)).toReal +
          (Lebesgue_measure (EuclideanSpace'.prod S₁ (B₂.toSet \ S₂))).toReal := by
      have := congrArg EReal.toReal h_m_part
      have h_fin_P01 : Lebesgue_measure (EuclideanSpace'.prod S₁ S₂) +
          Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) ≠ ⊤ :=
        EReal.add_ne_top h_fin_P₀ h_fin_P₁
      have h_bot_P01 : Lebesgue_measure (EuclideanSpace'.prod S₁ S₂) +
          Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (add_nonneg (Lebesgue_outer_measure.nonneg _) (Lebesgue_outer_measure.nonneg _))
      rwa [EReal.toReal_add h_fin_P01 h_bot_P01 h_fin_P₂ (h_ne_bot_all _),
          EReal.toReal_add h_fin_P₀ (h_ne_bot_all _) h_fin_P₁ (h_ne_bot_all _)] at this
    have hr_box : (Lebesgue_measure (EuclideanSpace'.prod B₁.toSet B₂.toSet)).toReal =
        (Lebesgue_measure B₁.toSet).toReal * (Lebesgue_measure B₂.toSet).toReal := by
      have := congrArg EReal.toReal h_m_box
      rwa [EReal.toReal_mul] at this
    have h_le₀ : (Lebesgue_measure (EuclideanSpace'.prod S₁ S₂)).toReal ≤
        (Lebesgue_measure S₁).toReal * (Lebesgue_measure S₂).toReal := by
      have h := EReal.toReal_le_toReal (Lebesgue_outer_measure.prod (E₁ := S₁) (E₂ := S₂))
        (h_ne_bot_all _) (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_S₁ (Lebesgue_outer_measure.nonneg _) h_fin_S₂)
      rwa [EReal.toReal_mul] at h
    have h_le₁ : (Lebesgue_measure (EuclideanSpace'.prod (B₁.toSet \ S₁) B₂.toSet)).toReal ≤
        (Lebesgue_measure (B₁.toSet \ S₁)).toReal * (Lebesgue_measure B₂.toSet).toReal := by
      have h := EReal.toReal_le_toReal (Lebesgue_outer_measure.prod (E₁ := B₁.toSet \ S₁) (E₂ := B₂.toSet))
        (h_ne_bot_all _) (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_D₁ (Lebesgue_outer_measure.nonneg _) h_fin_B₂)
      rwa [EReal.toReal_mul] at h
    have h_le₂ : (Lebesgue_measure (EuclideanSpace'.prod S₁ (B₂.toSet \ S₂))).toReal ≤
        (Lebesgue_measure S₁).toReal * (Lebesgue_measure (B₂.toSet \ S₂)).toReal := by
      have h := EReal.toReal_le_toReal (Lebesgue_outer_measure.prod (E₁ := S₁) (E₂ := B₂.toSet \ S₂))
        (h_ne_bot_all _) (h_mul_ne_top (Lebesgue_outer_measure.nonneg _) h_fin_S₁ (Lebesgue_outer_measure.nonneg _) h_fin_D₂)
      rwa [EReal.toReal_mul] at h
    have hr_eq₀ : (Lebesgue_measure (EuclideanSpace'.prod S₁ S₂)).toReal =
        (Lebesgue_measure S₁).toReal * (Lebesgue_measure S₂).toReal := by
      linarith [show (Lebesgue_measure B₁.toSet).toReal * (Lebesgue_measure B₂.toSet).toReal =
        (Lebesgue_measure S₁).toReal * (Lebesgue_measure S₂).toReal +
          (Lebesgue_measure (B₁.toSet \ S₁)).toReal * (Lebesgue_measure B₂.toSet).toReal +
          (Lebesgue_measure S₁).toReal * (Lebesgue_measure (B₂.toSet \ S₂)).toReal by
        rw [hr_B₁, add_mul, hr_B₂, mul_add]; ring]
    rw [← EReal.coe_toReal h_fin_P₀ (h_ne_bot_all _), ← EReal.coe_toReal h_fin_S₁ (h_ne_bot_all _),
        ← EReal.coe_toReal h_fin_S₂ (h_ne_bot_all _), ← EReal.coe_mul, hr_eq₀]
  let Q : (d : ℕ) → ℕ → Box d := fun d n =>
    { side := fun _ => BoundedInterval.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) }
  let A : (d : ℕ) → ℕ → Set (EuclideanSpace' d) := fun d n =>
    if n = 0 then (Q d 0).toSet else (Q d n).toSet \ (Q d (n - 1)).toSet
  have hQ_mono : ∀ {d m n : ℕ}, m ≤ n → (Q d m).toSet ⊆ (Q d n).toSet := by
    intro d m n hmn x hx i
    have hxi := hx i
    simp only [Q, BoundedInterval.set_Icc, Set.mem_Icc] at hxi ⊢
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hA_meas : ∀ d n, LebesgueMeasurable (A d n) := by
    intro d n
    rcases n with _ | n
    · exact IsElementary.measurable (IsElementary.box (Q d 0))
    · exact LebesgueMeasurable.sdiff (IsElementary.measurable (IsElementary.box (Q d (n + 1))))
        (IsElementary.measurable (IsElementary.box (Q d n)))
  have hA_disj : ∀ d, Set.univ.PairwiseDisjoint (A d) := by
    intro d i _ j _ hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hsub : A d i ⊆ (Q d i).toSet := by
        rcases i with _ | i <;> simp [A, Set.sdiff_subset]
      have h1 : x ∈ (Q d (j - 1)).toSet := hQ_mono (Nat.le_sub_one_of_lt hlt) (hsub hxi)
      have hj0 : j ≠ 0 := by omega
      simp only [A, hj0, ↓reduceIte, Set.mem_sdiff] at hxj
      exact hxj.2 h1
    · have hsub : A d j ⊆ (Q d j).toSet := by
        rcases j with _ | j <;> simp [A, Set.sdiff_subset]
      have h1 : x ∈ (Q d (i - 1)).toSet := hQ_mono (Nat.le_sub_one_of_lt hlt) (hsub hxj)
      have hi0 : i ≠ 0 := by omega
      simp only [A, hi0, ↓reduceIte, Set.mem_sdiff] at hxi
      exact hxi.2 h1
  have hA_univ : ∀ d, ⋃ n, A d n = Set.univ := by
    intro d
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ n : ℕ, x ∈ (Q d n).toSet := by
      rcases eq_or_ne d 0 with rfl | hd_pos
      · refine ⟨0, fun i => i.elim0⟩
      · have hd' : 0 < d := Nat.pos_of_ne_zero hd_pos
        obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hd'⟩, Finset.mem_univ _⟩ fun i => |x i|)
        refine ⟨N, fun i => ?_⟩
        have hi : |x i| < (N : ℝ) := lt_of_le_of_lt
          (Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)) hN
        simp only [Q, BoundedInterval.set_Icc, Set.mem_Icc]
        have := abs_le.mp (le_of_lt hi)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    classical
    let n := Nat.find hex
    refine ⟨n, ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp only [A, hn, ↓reduceIte]; exact hn ▸ Nat.find_spec hex
    · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      simp only [A, hn0, ↓reduceIte, Set.mem_sdiff]
      exact ⟨Nat.find_spec hex, Nat.find_min hex (Nat.sub_lt hn one_pos)⟩
  let S₁ : ℕ → Set (EuclideanSpace' d₁) := fun n => E₁ ∩ A d₁ n
  let S₂ : ℕ → Set (EuclideanSpace' d₂) := fun m => E₂ ∩ A d₂ m
  let P : ℕ → Set (EuclideanSpace' (d₁ + d₂)) := fun k =>
    EuclideanSpace'.prod (S₁ (Nat.unpair k).1) (S₂ (Nat.unpair k).2)
  have hS₁_meas : ∀ n, LebesgueMeasurable (S₁ n) := fun n => hE₁.inter (hA_meas d₁ n)
  have hS₂_meas : ∀ m, LebesgueMeasurable (S₂ m) := fun m => hE₂.inter (hA_meas d₂ m)
  have hP_meas : ∀ k, LebesgueMeasurable (P k) := fun k => LebesgueMeasurable.prod (hS₁_meas _) (hS₂_meas _)
  have hS₁_disj : Set.univ.PairwiseDisjoint S₁ := fun i hi j hj hij =>
    (hA_disj d₁ hi hj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hS₂_disj : Set.univ.PairwiseDisjoint S₂ := fun i hi j hj hij =>
    (hA_disj d₂ hi hj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hP_disj : Set.univ.PairwiseDisjoint P := by
    intro k _ l _ hkl
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxk hxl
    obtain ⟨⟨y₁, z₁⟩, ⟨hy₁, hz₁⟩, rfl⟩ := hxk
    obtain ⟨⟨y₂, z₂⟩, ⟨hy₂, hz₂⟩, heq⟩ := hxl
    obtain ⟨rfl, rfl⟩ := (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective heq
    have h_pair_ne : Nat.unpair k ≠ Nat.unpair l := fun h =>
      hkl (by rw [← Nat.pair_unpair k, ← Nat.pair_unpair l, h])
    by_cases h1 : (Nat.unpair k).1 = (Nat.unpair l).1
    · have h2 : (Nat.unpair k).2 ≠ (Nat.unpair l).2 := fun h => h_pair_ne (Prod.ext h1 h)
      exact Set.disjoint_left.mp (hS₂_disj (Set.mem_univ _) (Set.mem_univ _) h2) hz₁ hz₂
    · exact Set.disjoint_left.mp (hS₁_disj (Set.mem_univ _) (Set.mem_univ _) h1) hy₁ hy₂
  have hS₁_union : ⋃ n, S₁ n = E₁ := by
    rw [← Set.inter_iUnion, hA_univ d₁, Set.inter_univ]
  have hS₂_union : ⋃ m, S₂ m = E₂ := by
    rw [← Set.inter_iUnion, hA_univ d₂, Set.inter_univ]
  have hP_union : ⋃ k, P k = EuclideanSpace'.prod E₁ E₂ := by
    ext x
    simp only [Set.mem_iUnion, P, EuclideanSpace'.prod, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨k, ⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact ⟨(y, z), ⟨hy.1, hz.1⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hyE, hzE⟩, rfl⟩
      have hyA : y ∈ ⋃ n, A d₁ n := hA_univ d₁ ▸ Set.mem_univ y
      have hzA : z ∈ ⋃ m, A d₂ m := hA_univ d₂ ▸ Set.mem_univ z
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hyA
      obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hzA
      refine ⟨Nat.pair n m, (y, z), ?_, rfl⟩
      simp only [Nat.unpair_pair]
      exact ⟨⟨hyE, hyn⟩, ⟨hzE, hzm⟩⟩
  have h_add_P : Lebesgue_measure (EuclideanSpace'.prod E₁ E₂) = ∑' k, Lebesgue_measure (P k) := by
    rw [← hP_union]; exact Lebesgue_measure.countable_union hP_meas hP_disj
  have h_add_1 : Lebesgue_measure E₁ = ∑' n, Lebesgue_measure (S₁ n) := by
    rw [← hS₁_union]; exact Lebesgue_measure.countable_union hS₁_meas hS₁_disj
  have h_add_2 : Lebesgue_measure E₂ = ∑' m, Lebesgue_measure (S₂ m) := by
    rw [← hS₂_union]; exact Lebesgue_measure.countable_union hS₂_meas hS₂_disj
  have h_bounded_k : ∀ k, Lebesgue_measure (P k) =
      Lebesgue_measure (S₁ (Nat.unpair k).1) * Lebesgue_measure (S₂ (Nat.unpair k).2) := by
    intro k
    refine h_bounded (B₁ := Q d₁ (Nat.unpair k).1) (B₂ := Q d₂ (Nat.unpair k).2) (hS₁_meas _) (hS₂_meas _) ?_ ?_
    · refine Set.inter_subset_right.trans ?_
      rcases (Nat.unpair k).1 with _ | n <;> simp [A, Set.sdiff_subset]
    · refine Set.inter_subset_right.trans ?_
      rcases (Nat.unpair k).2 with _ | n <;> simp [A, Set.sdiff_subset]
  rw [h_add_P, h_add_1, h_add_2]
  rw [EReal.tsum_eq_coe_ennreal (fun k => show 0 ≤ Lebesgue_measure (P k) from Lebesgue_outer_measure.nonneg _),
      EReal.tsum_eq_coe_ennreal (fun n => show 0 ≤ Lebesgue_measure (S₁ n) from Lebesgue_outer_measure.nonneg _),
      EReal.tsum_eq_coe_ennreal (fun m => show 0 ≤ Lebesgue_measure (S₂ m) from Lebesgue_outer_measure.nonneg _),
      ← EReal.coe_ennreal_mul]
  congr 1
  have h_pair : (∑' k : ℕ, (Lebesgue_measure (P k)).toENNReal) =
      ∑' p : ℕ × ℕ, (Lebesgue_measure (S₁ p.1)).toENNReal * (Lebesgue_measure (S₂ p.2)).toENNReal := by
    rw [← Equiv.tsum_eq Nat.pairEquiv]
    refine tsum_congr fun p => ?_
    change (Lebesgue_measure (P (Nat.pair p.1 p.2))).toENNReal =
      (Lebesgue_measure (S₁ p.1)).toENNReal * (Lebesgue_measure (S₂ p.2)).toENNReal
    rw [h_bounded_k (Nat.pair p.1 p.2), Nat.unpair_pair]
    exact EReal.toENNReal_mul (Lebesgue_outer_measure.nonneg _)
  rw [h_pair, tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- Exercise 1.2.23 (Uniqueness of Lebesgue measure) -/
theorem Lebesgue_measure.unique {d:ℕ} (m: Set (EuclideanSpace' d) → EReal)
  (h_empty: m ∅ = 0) (h_pos: ∀ E, 0 ≤ m E)
  (h_add: ∀ E: ℕ → Set (EuclideanSpace' d), (Set.univ.PairwiseDisjoint E) → (∀ n, LebesgueMeasurable (E n)) → m (⋃ n, E n) = ∑' n, m (E n))
  (h_transl: ∀ (x : EuclideanSpace' d) (E : Set (EuclideanSpace' d)), m (E + {x}) = m E)
  (hnorm: m (Box.unit_cube d) = 1)
  : ∀ E, LebesgueMeasurable E → m E = Lebesgue_measure E := by
  -- [Exercise solution]
  have hm_union : ∀ {A B : Set (EuclideanSpace' d)}, LebesgueMeasurable A → LebesgueMeasurable B →
      Disjoint A B → m (A ∪ B) = m A + m B := by
    intro A B hA hB hdisj
    let S : ℕ → Set (EuclideanSpace' d) := fun n => if n = 0 then A else if n = 1 then B else ∅
    have hS_meas : ∀ n, LebesgueMeasurable (S n) := fun n => by
      rcases n with _ | _ | _ <;> simp [S, hA, hB, LebesgueMeasurable.empty]
    have hS_disj : Set.univ.PairwiseDisjoint S := by
      intro i _ j _ hij
      rcases i with _ | _ | i <;> rcases j with _ | _ | j
      · exact absurd rfl hij
      · exact hdisj
      · exact disjoint_bot_right
      · exact hdisj.symm
      · exact absurd rfl hij
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    have h_un : ⋃ n, S n = A ∪ B := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨n, hn⟩
        rcases n with _ | _ | _ <;> simp [S] at hn <;> tauto
      · rintro (hx | hx)
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩
    rw [← h_un, h_add S hS_disj hS_meas, EReal.tsum_eq_coe_ennreal (fun n => h_pos (S n))]
    have h_sum : ∑' n, (m (S n)).toENNReal = (m A).toENNReal + (m B).toENNReal := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [S, Finset.sum_range_succ]
      · intro n hn
        have hn2 : 2 ≤ n := by simp [Finset.mem_range] at hn; omega
        rcases n with _ | _ | n <;> try omega
        simp [S, h_empty]
    rw [h_sum, EReal.coe_ennreal_add, EReal.coe_toENNReal (h_pos A), EReal.coe_toENNReal (h_pos B)]
  have hm_mono : ∀ {A B : Set (EuclideanSpace' d)}, A ⊆ B → LebesgueMeasurable A → LebesgueMeasurable B →
      m A ≤ m B := fun hab hA hB => abstract_mono m h_empty h_pos h_add hab hA hB
  have hm_subadd_fin : ∀ {N : ℕ} {S : Fin N → Set (EuclideanSpace' d)},
      (∀ i, LebesgueMeasurable (S i)) → m (⋃ i, S i) ≤ ∑ i, m (S i) := by
    intro N
    induction N with
    | zero =>
      intro S _
      simp [h_empty]
    | succ N ih =>
      intro S hS
      have h_eq : (⋃ i : Fin (N + 1), S i) = (⋃ i : Fin N, S i.castSucc) ∪ S (Fin.last N) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
      rw [h_eq]
      let A := ⋃ i : Fin N, S i.castSucc
      let B := S (Fin.last N)
      have hA_meas : LebesgueMeasurable A := LebesgueMeasurable.finite_union (fun i => hS i.castSucc)
      have hB_meas : LebesgueMeasurable B := hS (Fin.last N)
      have h_ab : A ∪ B = A ∪ (B \ A) := by ext x; simp
      have h_le : m (A ∪ B) ≤ m A + m B := by
        rw [h_ab, hm_union hA_meas (hB_meas.sdiff hA_meas) disjoint_sdiff_self_right]
        exact add_le_add le_rfl (hm_mono Set.sdiff_subset (hB_meas.sdiff hA_meas) hB_meas)
      refine h_le.trans ?_
      rw [Fin.sum_univ_castSucc]
      exact add_le_add (ih (fun i => hS i.castSucc)) le_rfl
  have hm_subadd_nat : ∀ {S : ℕ → Set (EuclideanSpace' d)},
      (∀ n, LebesgueMeasurable (S n)) → m (⋃ n, S n) ≤ ∑' n, m (S n) := by
    intro S hS
    let F : ℕ → Set (EuclideanSpace' d) := fun n => S n \ ⋃ k ∈ Finset.range n, S k
    have hF_meas : ∀ n, LebesgueMeasurable (F n) := fun n =>
      (hS n).sdiff (LebesgueMeasurable.finset_union (fun k _ => hS k))
    have hF_disj : Set.univ.PairwiseDisjoint F := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
      · exact hxi.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxj.1)
    have hF_un : ⋃ n, F n = ⋃ n, S n := by
      ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, hn.1⟩
      · intro hx
        classical
        refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
        simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
        exact fun k hk => Nat.find_min hx hk
    rw [← hF_un, h_add F hF_disj hF_meas, EReal.tsum_eq_coe_ennreal (fun n => h_pos (F n)),
        EReal.tsum_eq_coe_ennreal (fun n => h_pos (S n))]
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    apply tsum_le_tsum
    intro n
    have h1 := hm_mono (Set.sdiff_subset : F n ⊆ S n) (hF_meas n) (hS n)
    rw [← EReal.coe_toENNReal (h_pos (F n)), ← EReal.coe_toENNReal (h_pos (S n))] at h1
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h1
  have hm_box_fin : ∀ (B : Box d), m B.toSet ≠ ⊤ := by
    intro B
    rcases eq_or_ne d 0 with rfl | hd0
    · by_cases hB : B.toSet = ∅
      · rw [hB, h_empty]; exact EReal.coe_ne_top 0
      · have hB_eq : B.toSet = (Box.unit_cube 0).toSet := by
          ext x; constructor <;> (intro _ i; exact i.elim0)
        rw [hB_eq, hnorm]; exact EReal.coe_ne_top 1
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      by_cases hB_empty : B.toSet = ∅
      · rw [hB_empty, h_empty]; exact EReal.coe_ne_top 0
      have hB_ne : B.toSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_empty
      have h_ab : ∀ i : Fin d, (B.side i).a ≤ (B.side i).b := fun i =>
        BoundedInterval.nonempty_implies_le (B.side i) (B.side_nonempty_of_nonempty hB_ne i)
      let M_lo : ℤ := ⌊Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun i => (B.side i).a)⌋ - 1
      let M_hi : ℤ := ⌈Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun i => (B.side i).b)⌉ + 1
      let Z : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc M_lo M_hi)
      let f_trans : (Fin d → ℤ) → Set (EuclideanSpace' d) := fun z =>
        (Box.unit_cube d).toSet + {WithLp.toLp 2 (fun i => (z i : ℝ))}
      have hB_cov : B.toSet ⊆ ⋃ z ∈ Z, f_trans z := by
        intro x hx
        let z : Fin d → ℤ := fun i => ⌈x i⌉ - 1
        have hz_mem : z ∈ Z := by
          simp only [Z, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          have hxi := (BoundedInterval.subset_iff _ _).mp (BoundedInterval.subset_Icc (B.side i)) (hx i)
          simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hxi
          have h_lo_le : (M_lo : ℝ) ≤ (z i : ℝ) := by
            have : Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j => (B.side j).a) ≤ (B.side i).a :=
              Finset.inf'_le (fun j => (B.side j).a) (Finset.mem_univ i)
            have hfl : (⌊Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j => (B.side j).a)⌋ : ℝ) ≤
                x i := le_trans (Int.floor_le _) (le_trans this hxi.1)
            have hce : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil (x i)
            have : (M_lo : ℝ) ≤ (z i : ℝ) := by
              push_cast [M_lo, z]; linarith
            exact this
          have h_le_hi : (z i : ℝ) ≤ (M_hi : ℝ) := by
            have : (B.side i).b ≤ Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j => (B.side j).b) :=
              Finset.le_sup' (fun j => (B.side j).b) (Finset.mem_univ i)
            have hce : x i ≤ (⌈Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j => (B.side j).b)⌉ : ℝ) :=
              le_trans hxi.2 (le_trans this (Int.le_ceil _))
            have h_lt : (z i : ℝ) < x i := by
              push_cast [z]
              exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (x i))
            have : (z i : ℝ) < (M_hi : ℝ) := by
              push_cast [M_hi]; linarith
            exact le_of_lt this
          exact ⟨by exact_mod_cast h_lo_le, by exact_mod_cast h_le_hi⟩
        refine Set.mem_biUnion hz_mem ?_
        refine ⟨WithLp.toLp 2 (fun i => x i - (z i : ℝ)), ?_, WithLp.toLp 2 (fun i => (z i : ℝ)), rfl, ?_⟩
        · intro i
          simp only [BoundedInterval.set_Ioc, Set.mem_Ioc]
          push_cast [z]
          have h1 := Int.ceil_lt_add_one (x i)
          have h2 := Int.le_ceil (x i)
          exact ⟨by linarith, by linarith⟩
        · apply PiLp.ext; intro i; simp
      have h_le_sum : m B.toSet ≤ (Z.card : EReal) := by
        have h_un_eq : (⋃ z ∈ Z, f_trans z) = ⋃ p : Z, f_trans p.1 := by ext x; simp
        have hZ_meas : ∀ p : Z, LebesgueMeasurable (f_trans p.1) := fun p =>
          (LebesgueMeasurable.translate _ _).mp (IsElementary.measurable (IsElementary.box (Box.unit_cube d)))
        let e : Z ≃ Fin Z.card := Fintype.equivFinOfCardEq (Fintype.card_coe Z)
        have h_un_fin : (⋃ p : Z, f_trans p.1) = ⋃ i : Fin Z.card, f_trans (e.symm i).1 := by
          ext x; simp only [Set.mem_iUnion]
          exact ⟨fun ⟨p, hp⟩ => ⟨e p, by simpa using hp⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
        have h_sub_le := hm_mono hB_cov (IsElementary.measurable (IsElementary.box B))
          (by rw [h_un_eq, h_un_fin]; exact LebesgueMeasurable.finite_union (fun i => hZ_meas (e.symm i)))
        rw [h_un_eq, h_un_fin] at h_sub_le
        have h_fin := hm_subadd_fin (fun i => hZ_meas (e.symm i))
        have h_eq_card : (∑ i : Fin Z.card, m (f_trans (e.symm i).1)) = (Z.card : EReal) := by
          have h_one : ∀ i : Fin Z.card, m (f_trans (e.symm i).1) = 1 := fun i => by
            dsimp [f_trans]; rw [h_transl, hnorm]
          simp_rw [h_one]
          have h_sum_one : ∀ k : ℕ, (∑ _i : Fin k, (1 : EReal)) = (k : EReal) := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [Fin.sum_univ_castSucc, ih]; push_cast; rfl
          exact h_sum_one Z.card
        exact h_sub_le.trans (h_fin.trans (le_of_eq h_eq_card))
      exact ne_top_of_le_ne_top (EReal.coe_ne_top (Z.card : ℝ)) h_le_sum
  have hm_elem_fin : ∀ (A : Set (EuclideanSpace' d)) (hA : IsElementary A), m A ≠ ⊤ := by
    intro A hA
    obtain ⟨T, rfl⟩ := hA
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    have h_un : (⋃ B ∈ T, B.toSet) = ⋃ i : Fin T.card, (e.symm i).1.toSet := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨B, hB, hx⟩ => ⟨e ⟨B, hB⟩, by simpa using hx⟩, fun ⟨i, hi⟩ => ⟨(e.symm i).1, (e.symm i).2, hi⟩⟩
    rw [h_un]
    refine ne_top_of_le_ne_top ?_ (hm_subadd_fin (fun i => IsElementary.measurable (IsElementary.box (e.symm i).1)))
    have h_fin_sum : ∀ {N : ℕ} (f : Fin N → EReal), (∀ i, f i ≠ ⊤) → ∑ i, f i ≠ ⊤ := by
      intro N
      induction N with
      | zero => intro _ _; simp
      | succ N ih =>
        intro f hf
        rw [Fin.sum_univ_castSucc]
        exact EReal.add_ne_top (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf _)
    exact h_fin_sum _ (fun i => hm_box_fin _)
  have hm_elem : ∀ (A : Set (EuclideanSpace' d)) (hA : IsElementary A), m A = Lebesgue_measure A := by
    have h_ne_bot_m : ∀ A, m A ≠ ⊥ := fun A => ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (h_pos A)
    let m' : (A : Set (EuclideanSpace' d)) → IsElementary A → ℝ := fun A _ => (m A).toReal
    have hm'_nonneg : ∀ A hA, m' A hA ≥ 0 := fun A hA =>
      EReal.coe_nonneg.mp ((EReal.coe_toReal (hm_elem_fin A hA) (h_ne_bot_m A)).symm ▸ h_pos A)
    have hm'_add : ∀ A B hA hB, Disjoint A B → m' (A ∪ B) (hA.union hB) = m' A hA + m' B hB := by
      intro A B hA hB hdisj
      dsimp [m']
      have h_eq := hm_union (IsElementary.measurable hA) (IsElementary.measurable hB) hdisj
      have := congrArg EReal.toReal h_eq
      rwa [EReal.toReal_add (hm_elem_fin A hA) (h_ne_bot_m A)
          (hm_elem_fin B hB) (h_ne_bot_m B)] at this
    have hm'_trans : ∀ A hA x, m' (A + {x}) (hA.translate x) = m' A hA := fun A hA x => by
      dsimp [m']; rw [h_transl]
    have hm'_cube : m' (Box.unit_cube d) (IsElementary.box _) = 1 := by
      dsimp [m']; rw [hnorm]; simp
    have h_uniq := IsElementary.measure_uniq' hm'_nonneg hm'_add hm'_trans hm'_cube
    intro A hA
    change m A = Lebesgue_outer_measure A
    rw [Lebesgue_outer_measure.elementary A hA]
    have h1 := h_uniq A hA
    dsimp [m'] at h1
    rw [← EReal.coe_toReal (hm_elem_fin A hA) (h_ne_bot_m A), h1]
  have hm_open : ∀ (U : Set (EuclideanSpace' d)), IsOpen U → m U = Lebesgue_measure U := by
    intro U hU
    by_cases hU_empty : U = ∅
    · rw [hU_empty, h_empty]
      exact (Lebesgue_outer_measure.of_empty d).symm
    have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU_empty
    rcases eq_or_ne d 0 with rfl | hd0
    · have hU_eq : U = (Box.unit_cube 0).toSet := by
        ext x
        constructor
        · intro _ i; exact i.elim0
        · intro _
          obtain ⟨y, hy⟩ := hU_ne
          have hxy : x = y := PiLp.ext fun i => i.elim0
          rwa [hxy]
      rw [hU_eq]
      exact hm_elem _ (IsElementary.box _)
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have h_dyadic_cov : ∀ x ∈ U, ∃ (n : ℕ) (a : Fin d → ℤ),
          x ∈ (DyadicCube (n : ℤ) a).toSet ∧ (DyadicCube (n : ℤ) a).toSet ⊆ U := by
        intro x hxU
        obtain ⟨ε, hε_pos, h_ball⟩ := Metric.isOpen_iff.mp hU x hxU
        obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) / ε)
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n))
        have hd_lt : (d : ℝ) < ε * (2 : ℝ) ^ n := by
          have h1 : (d : ℝ) / ε < (2 : ℝ) ^ n := lt_trans hn hn_lt_pow
          rw [div_lt_iff₀ hε_pos] at h1
          linarith
        let a : Fin d → ℤ := fun i => ⌊x i * (2 : ℝ) ^ n⌋
        refine ⟨n, a, ?_, ?_⟩
        · intro i
          simp only [DyadicCube, BoundedInterval.set_Icc, Set.mem_Icc, zpow_natCast]
          have h1 : (a i : ℝ) ≤ x i * (2 : ℝ) ^ n := Int.floor_le _
          have h2 : x i * (2 : ℝ) ^ n < (a i : ℝ) + 1 := Int.lt_floor_add_one _
          exact ⟨(div_le_iff₀ h2n_pos).mpr h1, (le_div_iff₀ h2n_pos).mpr (le_of_lt h2)⟩
        · intro y hy
          apply h_ball
          rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
          have h_coord_le : ∀ i : Fin d, |y i - x i| ≤ ((2 : ℝ) ^ n)⁻¹ := by
            intro i
            have hyi := hy i
            simp only [DyadicCube, BoundedInterval.set_Icc, Set.mem_Icc, zpow_natCast] at hyi
            have h1 : (a i : ℝ) / (2 : ℝ) ^ n ≤ x i := (div_le_iff₀ h2n_pos).mpr (Int.floor_le _)
            have h2 : x i ≤ ((a i : ℝ) + 1) / (2 : ℝ) ^ n :=
              (le_div_iff₀ h2n_pos).mpr (le_of_lt (Int.lt_floor_add_one _))
            have hdiff : ((a i : ℝ) + 1) / (2 : ℝ) ^ n - (a i : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
              ring
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          have h_sum_le : ∑ i : Fin d, ‖y i - x i‖ ^ (2 : ℕ) ≤ (d : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
            calc ∑ i : Fin d, ‖y i - x i‖ ^ (2 : ℕ)
                ≤ ∑ _i : Fin d, (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
                  apply Finset.sum_le_sum; intro i _
                  rw [Real.norm_eq_abs, sq_abs]
                  have h_abs := abs_le.mp (h_coord_le i)
                  exact sq_le_sq' (by linarith [h_abs.1, inv_nonneg.mpr (le_of_lt h2n_pos)]) h_abs.2
              _ = (d : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by simp
          have h_sqrt : √(∑ i : Fin d, ‖y i - x i‖ ^ (2 : ℕ)) ≤ (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
            calc √(∑ i : Fin d, ‖y i - x i‖ ^ (2 : ℕ))
                ≤ √((d : ℝ) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  refine h_sum_le.trans ?_
                  have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
                    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
                    nlinarith
                  exact mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
              _ = √(((d : ℝ) * ((2 : ℝ) ^ n)⁻¹) ^ 2) := by ring_nf
              _ = (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := Real.sqrt_sq (by positivity)
          have h_lt_eps : (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ < ε := by
            rw [← div_eq_mul_inv, div_lt_iff₀ h2n_pos]
            exact hd_lt
          simpa using h_sqrt.trans_lt h_lt_eps
      let P_type := { p : ℕ × (Fin d → ℤ) // (DyadicCube (p.1 : ℤ) p.2).toSet ⊆ U }
      have hP_nonempty : Nonempty P_type := by
        obtain ⟨x, hx⟩ := hU_ne
        obtain ⟨n, a, _, hsub⟩ := h_dyadic_cov x hx
        exact ⟨⟨(n, a), hsub⟩⟩
      have hP_countable : Countable P_type := inferInstance
      obtain ⟨q, hq_surj⟩ := exists_surjective_nat P_type
      let Q : ℕ → Box d := fun k => DyadicCube ((q k).1.1 : ℤ) (q k).1.2
      have hQ_eq : U = ⋃ k : ℕ, (Q k).toSet := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hxU
          obtain ⟨n, a, hxa, hsub⟩ := h_dyadic_cov x hxU
          obtain ⟨k, hk⟩ := hq_surj ⟨(n, a), hsub⟩
          refine ⟨k, ?_⟩
          have hk' : (q k).1 = (n, a) := congrArg Subtype.val hk
          dsimp [Q]; rw [hk']; exact hxa
        · rintro ⟨k, hxk⟩
          exact (q k).2 hxk
      let D : ℕ → Set (EuclideanSpace' d) := fun k => (Q k).toSet \ ⋃ j ∈ Finset.range k, (Q j).toSet
      have hD_elem : ∀ k, IsElementary (D k) := by
        intro k
        have h_fin_elem : ∀ s : Finset ℕ, IsElementary (⋃ j ∈ s, (Q j).toSet) := by
          intro s
          induction s using Finset.induction with
          | empty => simp [IsElementary.empty]
          | insert a s has ih =>
            rw [Finset.set_biUnion_insert]
            exact (IsElementary.box (Q a)).union ih
        exact (IsElementary.box (Q k)).sdiff (h_fin_elem (Finset.range k))
      have hD_meas : ∀ k, LebesgueMeasurable (D k) := fun k => IsElementary.measurable (hD_elem k)
      have hD_disj : Set.univ.PairwiseDisjoint D := by
        intro i _ j _ hij
        dsimp [Function.onFun]
        rw [Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
        · exact hxi.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxj.1)
      have hD_un : ⋃ k, D k = U := by
        rw [hQ_eq]
        ext x; simp only [Set.mem_iUnion, D]
        constructor
        · rintro ⟨k, hxk⟩; exact ⟨k, hxk.1⟩
        · intro hx
          classical
          refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
          simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
          exact fun j hj => Nat.find_min hx hj
      rw [← hD_un, h_add D hD_disj hD_meas, Lebesgue_measure.countable_union hD_meas hD_disj]
      congr 1; ext k
      exact hm_elem (D k) (hD_elem k)
  have h_open_meas : ∀ (V : Set (EuclideanSpace' d)), IsOpen V → LebesgueMeasurable V := by
    intro V hV ε hε
    exact ⟨V, hV, Set.Subset.rfl, by simp [Lebesgue_outer_measure.of_empty, le_of_lt hε]⟩
  have hm_bounded : ∀ {C : Box d} {S : Set (EuclideanSpace' d)},
      LebesgueMeasurable S → S ⊆ C.toSet → m S = Lebesgue_measure S := by
    intro C S hS hSC
    have _ := ne_top_of_le_ne_top (hm_box_fin C)
      (hm_mono hSC hS (IsElementary.measurable (IsElementary.box C)))
    apply le_antisymm
    · apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      obtain ⟨U, hU_open, hSU, hU_diff⟩ := hS (ε : EReal) (EReal.coe_pos.mpr hε)
      have hU_meas := h_open_meas U hU_open
      have h_U_eq : Lebesgue_measure U = Lebesgue_measure S + Lebesgue_measure (U \ S) := by
        conv_lhs => rw [(Set.union_sdiff_cancel hSU).symm]
        exact Lebesgue_measure.union hS (hU_meas.sdiff hS) (by ext x; simp)
      calc m S ≤ m U := hm_mono hSU hS hU_meas
        _ = Lebesgue_measure U := hm_open U hU_open
        _ = Lebesgue_measure S + Lebesgue_measure (U \ S) := h_U_eq
        _ ≤ Lebesgue_measure S + (ε : EReal) := add_le_add le_rfl hU_diff
    · apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨U, hU_open, hSU, hU_diff⟩ := hS ((ε / 2 : ℝ) : EReal) (EReal.coe_pos.mpr hε2)
      have hU_meas := h_open_meas U hU_open
      have hUS_meas : LebesgueMeasurable (U \ S) := hU_meas.sdiff hS
      obtain ⟨V, hV_open, hUSV, hV_diff⟩ := hUS_meas ((ε / 2 : ℝ) : EReal) (EReal.coe_pos.mpr hε2)
      have hV_meas := h_open_meas V hV_open
      have h_V_eq : Lebesgue_measure V = Lebesgue_measure (U \ S) + Lebesgue_measure (V \ (U \ S)) := by
        conv_lhs => rw [(Set.union_sdiff_cancel hUSV).symm]
        exact Lebesgue_measure.union hUS_meas (hV_meas.sdiff hUS_meas) (by ext x; simp)
      have hm_US_le : m (U \ S) ≤ (ε : EReal) := by
        calc m (U \ S) ≤ m V := hm_mono hUSV hUS_meas hV_meas
          _ = Lebesgue_measure V := hm_open V hV_open
          _ = Lebesgue_measure (U \ S) + Lebesgue_measure (V \ (U \ S)) := h_V_eq
          _ ≤ ((ε / 2 : ℝ) : EReal) + ((ε / 2 : ℝ) : EReal) := add_le_add hU_diff hV_diff
          _ = (ε : EReal) := by rw [← EReal.coe_add, add_halves]
      have h_mU_eq : m U = m S + m (U \ S) := by
        conv_lhs => rw [(Set.union_sdiff_cancel hSU).symm]
        exact hm_union hS hUS_meas disjoint_sdiff_self_right
      calc Lebesgue_measure S ≤ Lebesgue_measure U := Lebesgue_outer_measure.mono hSU
        _ = m U := (hm_open U hU_open).symm
        _ = m S + m (U \ S) := h_mU_eq
        _ ≤ m S + (ε : EReal) := add_le_add le_rfl hm_US_le
  let Q : ℕ → Box d := fun n => { side := fun _ => BoundedInterval.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) }
  let A : ℕ → Set (EuclideanSpace' d) := fun n =>
    if n = 0 then (Q 0).toSet else (Q n).toSet \ (Q (n - 1)).toSet
  have hQ_mono : ∀ {m n : ℕ}, m ≤ n → (Q m).toSet ⊆ (Q n).toSet := by
    intro m n hmn x hx i
    have hxi := hx i
    simp only [Q, BoundedInterval.set_Icc, Set.mem_Icc] at hxi ⊢
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hA_meas : ∀ n, LebesgueMeasurable (A n) := by
    intro n
    rcases n with _ | n
    · exact IsElementary.measurable (IsElementary.box (Q 0))
    · exact LebesgueMeasurable.sdiff (IsElementary.measurable (IsElementary.box (Q (n + 1))))
        (IsElementary.measurable (IsElementary.box (Q n)))
  have hA_disj : Set.univ.PairwiseDisjoint A := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hsub : A i ⊆ (Q i).toSet := by rcases i with _ | i <;> simp [A, Set.sdiff_subset]
      have h1 : x ∈ (Q (j - 1)).toSet := hQ_mono (Nat.le_sub_one_of_lt hlt) (hsub hxi)
      have hj0 : j ≠ 0 := by omega
      simp only [A, hj0, ↓reduceIte, Set.mem_sdiff] at hxj
      exact hxj.2 h1
    · have hsub : A j ⊆ (Q j).toSet := by rcases j with _ | j <;> simp [A, Set.sdiff_subset]
      have h1 : x ∈ (Q (i - 1)).toSet := hQ_mono (Nat.le_sub_one_of_lt hlt) (hsub hxj)
      have hi0 : i ≠ 0 := by omega
      simp only [A, hi0, ↓reduceIte, Set.mem_sdiff] at hxi
      exact hxi.2 h1
  have hA_univ : ⋃ n, A n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ n : ℕ, x ∈ (Q n).toSet := by
      rcases eq_or_ne d 0 with rfl | hd0
      · refine ⟨0, fun i => i.elim0⟩
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ fun i => |x i|)
        refine ⟨N, fun i => ?_⟩
        have hi : |x i| < (N : ℝ) := lt_of_le_of_lt
          (Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)) hN
        simp only [Q, BoundedInterval.set_Icc, Set.mem_Icc]
        have := abs_le.mp (le_of_lt hi)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    classical
    let n := Nat.find hex
    refine ⟨n, ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp only [A, hn, ↓reduceIte]; exact hn ▸ Nat.find_spec hex
    · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      simp only [A, hn0, ↓reduceIte, Set.mem_sdiff]
      exact ⟨Nat.find_spec hex, Nat.find_min hex (Nat.sub_lt hn one_pos)⟩
  intro E hE
  let En : ℕ → Set (EuclideanSpace' d) := fun n => E ∩ A n
  have hEn_meas : ∀ n, LebesgueMeasurable (En n) := fun n => hE.inter (hA_meas n)
  have hEn_disj : Set.univ.PairwiseDisjoint En := fun i hi j hj hij =>
    (hA_disj hi hj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hEn_un : ⋃ n, En n = E := by rw [← Set.inter_iUnion, hA_univ, Set.inter_univ]
  rw [← hEn_un, h_add En hEn_disj hEn_meas, Lebesgue_measure.countable_union hEn_meas hEn_disj]
  congr 1; ext n
  apply hm_bounded (C := Q n) (hEn_meas n)
  refine Set.inter_subset_right.trans ?_
  rcases n with _ | n <;> simp [A, Set.sdiff_subset]

/-- Exercise 1.2.24(i) (Lebesgue measure as the completion of elementary measure). -/
def IsElementary.ae_equiv {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A):
Setoid (Set A) := {
   r E F := IsNull (Subtype.val '' (_root_.symmDiff E F))
   iseqv := by
     -- [Exercise solution]
     refine ⟨?_, ?_, ?_⟩
     · intro E
       simp only [IsNull, symmDiff_self, Set.bot_eq_empty, Set.image_empty]
       exact Lebesgue_outer_measure.of_empty d
     · intro E F h
       rw [symmDiff_comm]
       exact h
     · intro E F G hEF hFG
       apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
       have h_sub : Subtype.val '' (_root_.symmDiff E G) ⊆
           Subtype.val '' (_root_.symmDiff E F) ∪ Subtype.val '' (_root_.symmDiff F G) := by
         rintro x ⟨a, ha, rfl⟩
         rcases ha with ⟨haE, haG⟩ | ⟨haG, haE⟩
         · by_cases haF : a ∈ F
           · exact Or.inr ⟨a, Or.inl ⟨haF, haG⟩, rfl⟩
           · exact Or.inl ⟨a, Or.inl ⟨haE, haF⟩, rfl⟩
         · by_cases haF : a ∈ F
           · exact Or.inl ⟨a, Or.inr ⟨haF, haE⟩, rfl⟩
           · exact Or.inr ⟨a, Or.inr ⟨haG, haF⟩, rfl⟩
       calc Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E G))
           ≤ Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F) ∪ Subtype.val '' (_root_.symmDiff F G)) :=
             Lebesgue_outer_measure.mono h_sub
         _ ≤ Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) +
               Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F G)) :=
             Lebesgue_outer_measure.union_le_add _ _
         _ = 0 + 0 := by rw [hEF, hFG]
         _ = 0 := add_zero 0
}

def IsElementary.ae_subsets {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) := Quotient hA.ae_equiv

def IsElementary.ae_quot {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: Set A): hA.ae_subsets := Quotient.mk' (s := hA.ae_equiv) E

/-- Exercise 1.2.24(ii) (Lebesgue measure as the completion of elementary measure). -/
noncomputable def IsElementary.dist {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : hA.ae_subsets → hA.ae_subsets → ℝ := Quotient.lift₂ (fun E F ↦ (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F))).toReal) (by
  -- [Exercise solution]
  intro E₁ F₁ E₂ F₂ h1 h2
  have h1' : IsNull (Subtype.val '' (_root_.symmDiff E₁ E₂)) := h1
  have h2' : IsNull (Subtype.val '' (_root_.symmDiff F₁ F₂)) := h2
  have h_le : ∀ (X₁ X₂ Y₁ Y₂ : Set A),
      IsNull (Subtype.val '' (_root_.symmDiff X₁ Y₁)) →
      IsNull (Subtype.val '' (_root_.symmDiff X₂ Y₂)) →
      Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff X₁ X₂)) ≤
        Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Y₁ Y₂)) := by
    intro X₁ X₂ Y₁ Y₂ hX₁ hX₂
    have h_sub : Subtype.val '' (_root_.symmDiff X₁ X₂) ⊆
        Subtype.val '' (_root_.symmDiff Y₁ Y₂) ∪
          (Subtype.val '' (_root_.symmDiff X₁ Y₁) ∪ Subtype.val '' (_root_.symmDiff X₂ Y₂)) := by
      rintro x ⟨a, ha, rfl⟩
      rcases ha with ⟨ha1, ha2⟩ | ⟨ha2, ha1⟩
      · by_cases haY1 : a ∈ Y₁
        · by_cases haY2 : a ∈ Y₂
          · exact Or.inr (Or.inr ⟨a, Or.inr ⟨haY2, ha2⟩, rfl⟩)
          · exact Or.inl ⟨a, Or.inl ⟨haY1, haY2⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨a, Or.inl ⟨ha1, haY1⟩, rfl⟩)
      · by_cases haY2 : a ∈ Y₂
        · by_cases haY1 : a ∈ Y₁
          · exact Or.inr (Or.inl ⟨a, Or.inr ⟨haY1, ha1⟩, rfl⟩)
          · exact Or.inl ⟨a, Or.inr ⟨haY2, haY1⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨a, Or.inl ⟨ha2, haY2⟩, rfl⟩)
    calc Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff X₁ X₂))
        ≤ Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Y₁ Y₂) ∪
            (Subtype.val '' (_root_.symmDiff X₁ Y₁) ∪ Subtype.val '' (_root_.symmDiff X₂ Y₂))) :=
          Lebesgue_outer_measure.mono h_sub
      _ ≤ Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Y₁ Y₂)) +
            (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff X₁ Y₁)) +
              Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff X₂ Y₂))) :=
          (Lebesgue_outer_measure.union_le_add _ _).trans
            (add_le_add le_rfl (Lebesgue_outer_measure.union_le_add _ _))
      _ = Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Y₁ Y₂)) := by
          rw [hX₁, hX₂, add_zero, add_zero]
  have h_eq : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E₁ F₁)) =
      Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E₂ F₂)) := by
    apply le_antisymm
    · exact h_le E₁ F₁ E₂ F₂ h1' h2'
    · rw [symmDiff_comm E₁ E₂] at h1'
      rw [symmDiff_comm F₁ F₂] at h2'
      exact h_le E₂ F₂ E₁ F₁ h1' h2'
  rw [h_eq])

noncomputable instance IsElementary.metric {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : MetricSpace hA.ae_subsets := {
    dist := hA.dist
    dist_self := by
      -- [Exercise solution]
      intro x
      induction x using Quotient.ind with
      | _ E =>
        change (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E E))).toReal = 0
        simp [symmDiff_self, Lebesgue_outer_measure.of_empty]
    eq_of_dist_eq_zero := by
      -- [Exercise solution]
      intro x y hxy
      induction x using Quotient.ind with
      | _ E =>
        induction y using Quotient.ind with
        | _ F =>
          apply Quotient.sound
          change IsNull (Subtype.val '' (_root_.symmDiff E F))
          change (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F))).toReal = 0 at hxy
          have h_fin : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) ≠ ⊤ := by
            refine ne_top_of_le_ne_top ?_ (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A _))
            rw [Lebesgue_outer_measure.elementary A hA]
            exact EReal.coe_ne_top _
          have h_ne_bot : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) ≠ ⊥ :=
            ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg _)
          show Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) = 0
          rw [← EReal.coe_toReal h_fin h_ne_bot, hxy, EReal.coe_zero]
    dist_comm := by
      -- [Exercise solution]
      intro x y
      induction x using Quotient.ind with
      | _ E =>
        induction y using Quotient.ind with
        | _ F =>
          change (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F))).toReal =
            (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F E))).toReal
          rw [symmDiff_comm]
    dist_triangle := by
      -- [Exercise solution]
      intro x y z
      induction x using Quotient.ind with
      | _ E =>
        induction y using Quotient.ind with
        | _ F =>
          induction z using Quotient.ind with
          | _ G =>
            change (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E G))).toReal ≤
              (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F))).toReal +
                (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F G))).toReal
            have h_sub : Subtype.val '' (_root_.symmDiff E G) ⊆
                Subtype.val '' (_root_.symmDiff E F) ∪ Subtype.val '' (_root_.symmDiff F G) := by
              rintro a ⟨b, hb, rfl⟩
              rcases hb with ⟨hbE, hbG⟩ | ⟨hbG, hbE⟩
              · by_cases hbF : b ∈ F
                · exact Or.inr ⟨b, Or.inl ⟨hbF, hbG⟩, rfl⟩
                · exact Or.inl ⟨b, Or.inl ⟨hbE, hbF⟩, rfl⟩
              · by_cases hbF : b ∈ F
                · exact Or.inl ⟨b, Or.inr ⟨hbF, hbE⟩, rfl⟩
                · exact Or.inr ⟨b, Or.inr ⟨hbG, hbF⟩, rfl⟩
            have h_le : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E G)) ≤
                Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) +
                  Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F G)) :=
              (Lebesgue_outer_measure.mono h_sub).trans (Lebesgue_outer_measure.union_le_add _ _)
            have h_fin_S : ∀ S : Set A, Lebesgue_outer_measure (Subtype.val '' S) ≠ ⊤ := by
              intro S
              refine ne_top_of_le_ne_top ?_ (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A S))
              rw [Lebesgue_outer_measure.elementary A hA]
              exact EReal.coe_ne_top _
            have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ :=
              fun S => ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S)
            have h_add_fin : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E F)) +
                Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F G)) ≠ ⊤ :=
              EReal.add_ne_top (h_fin_S _) (h_fin_S _)
            have h_real := EReal.toReal_le_toReal h_le (h_ne_bot _) h_add_fin
            rwa [EReal.toReal_add (h_fin_S _) (h_ne_bot _) (h_fin_S _) (h_ne_bot _)] at h_real
  }

instance IsElementary.complete {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : CompleteSpace hA.ae_subsets := by
  -- [Exercise solution]
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h_step : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Dist.dist (u m) (u n) < (1 / 2 : ℝ) ^ k :=
    fun k => Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
  let N_of : ℕ → ℕ := fun k => (h_step k).choose
  let sub : ℕ → ℕ := Nat.rec (N_of 0) (fun k prev => max (prev + 1) (N_of (k + 1)))
  have h_sub_ge : ∀ k, N_of k ≤ sub k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have h_sub_step : ∀ k, sub k < sub (k + 1) := by
    intro k
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub k)) (le_max_left _ _)
  have h_dist_step : ∀ k, Dist.dist (u (sub k)) (u (sub (k + 1))) < (1 / 2 : ℝ) ^ k := by
    intro k
    exact (h_step k).choose_spec (sub k) (h_sub_ge k) (sub (k + 1)) (le_of_lt (h_sub_ge k |>.trans_lt (h_sub_step k)))
  let E : ℕ → Set A := fun k => Quotient.out (u (sub k))
  have hE_quot : ∀ k, hA.ae_quot (E k) = u (sub k) := fun k => Quotient.out_eq (u (sub k))
  let L : Set A := ⋃ M : ℕ, ⋂ k : ℕ, E (M + k)
  have h_symm_cov : ∀ k : ℕ, _root_.symmDiff (E k) L ⊆ ⋃ j : ℕ, _root_.symmDiff (E (k + j)) (E (k + j + 1)) := by
    intro k a ha
    rcases ha with ⟨haEk, haL⟩ | ⟨haL, haEk⟩
    · have hex : ∃ j : ℕ, a ∉ E (k + j) := by
        by_contra hall
        push Not at hall
        exact haL (Set.mem_iUnion.mpr ⟨k, Set.mem_iInter.mpr hall⟩)
      classical
      let j₀ := Nat.find hex
      have hj₀_spec : a ∉ E (k + j₀) := Nat.find_spec hex
      have hj₀_pos : 0 < j₀ := by
        by_contra h0
        have : j₀ = 0 := by omega
        rw [this, add_zero] at hj₀_spec
        exact hj₀_spec haEk
      refine Set.mem_iUnion.mpr ⟨j₀ - 1, Or.inl ⟨?_, ?_⟩⟩
      · exact not_not.mp (Nat.find_min hex (Nat.sub_lt hj₀_pos one_pos))
      · rwa [show k + (j₀ - 1) + 1 = k + j₀ by omega]
    · obtain ⟨M, hM⟩ := Set.mem_iUnion.mp haL
      have hM' := Set.mem_iInter.mp hM k
      have hex : ∃ j : ℕ, a ∈ E (k + j) := ⟨M, by rwa [add_comm]⟩
      classical
      let j₀ := Nat.find hex
      have hj₀_spec : a ∈ E (k + j₀) := Nat.find_spec hex
      have hj₀_pos : 0 < j₀ := by
        by_contra h0
        have : j₀ = 0 := by omega
        rw [this, add_zero] at hj₀_spec
        exact haEk hj₀_spec
      refine Set.mem_iUnion.mpr ⟨j₀ - 1, Or.inr ⟨?_, ?_⟩⟩
      · rwa [show k + (j₀ - 1) + 1 = k + j₀ by omega]
      · exact Nat.find_min hex (Nat.sub_lt hj₀_pos one_pos)
  have h_dist_L : ∀ k : ℕ, Dist.dist (u (sub k)) (hA.ae_quot L) ≤ (1 / 2 : ℝ) ^ k * 2 := by
    intro k
    rw [← hE_quot k]
    change (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E k) L))).toReal ≤ (1 / 2 : ℝ) ^ k * 2
    have h_sub_img : Subtype.val '' (_root_.symmDiff (E k) L) ⊆
        ⋃ j : ℕ, Subtype.val '' (_root_.symmDiff (E (k + j)) (E (k + j + 1))) := by
      rintro x ⟨a, ha, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h_symm_cov k ha)
      exact Set.mem_iUnion.mpr ⟨j, a, hj, rfl⟩
    have h_outer_le : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E k) L)) ≤
        ∑' j : ℕ, Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E (k + j)) (E (k + j + 1)))) :=
      (Lebesgue_outer_measure.mono h_sub_img).trans (Lebesgue_outer_measure.union_le _)
    have h_fin_S : ∀ S : Set A, Lebesgue_outer_measure (Subtype.val '' S) ≠ ⊤ := by
      intro S
      refine ne_top_of_le_ne_top ?_ (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A S))
      rw [Lebesgue_outer_measure.elementary A hA]
      exact EReal.coe_ne_top _
    have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ :=
      fun S => ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S)
    have h_term_le : ∀ j : ℕ, Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E (k + j)) (E (k + j + 1)))) ≤
        (((1 / 2 : ℝ) ^ (k + j) : ℝ) : EReal) := by
      intro j
      have h_eq_dist : ((Dist.dist (u (sub (k + j))) (u (sub (k + j + 1))) : ℝ) : EReal) =
          Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E (k + j)) (E (k + j + 1)))) := by
        rw [← hE_quot (k + j), ← hE_quot (k + j + 1)]
        change (((Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E (k + j)) (E (k + j + 1))))).toReal : ℝ) : EReal) = _
        exact EReal.coe_toReal (h_fin_S _) (h_ne_bot _)
      rw [← h_eq_dist]
      exact EReal.coe_le_coe_iff.mpr (le_of_lt (h_dist_step (k + j)))
    have h_summable : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (k + j)) := by
      have : (fun j : ℕ => (1 / 2 : ℝ) ^ (k + j)) = fun j => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_add]
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h_tsum_le : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff (E k) L)) ≤
        ((∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j) : ℝ) : EReal) := by
      refine h_outer_le.trans ?_
      rw [EReal.coe_tsum_of_nonneg (fun _ => by positivity) h_summable]
      exact EReal.tsum_le_coe_tsum_of_forall_le (fun _ => Lebesgue_outer_measure.nonneg _)
        (fun _ => by positivity) h_summable h_term_le
    have h_geom : ∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j) = (1 / 2 : ℝ) ^ k * 2 := by
      have : (fun j : ℕ => (1 / 2 : ℝ) ^ (k + j)) = fun j => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_add]
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [h_geom] at h_tsum_le
    have h_real := EReal.toReal_le_toReal h_tsum_le (h_ne_bot _) (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at h_real
  use hA.ae_quot L
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) two_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hK_mul : (1 / 2 : ℝ) ^ K * 2 < ε / 2 := (lt_div_iff₀ two_pos).mp hK
  have h_sub_ge_id : ∀ k : ℕ, k ≤ sub k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (h_sub_step k)
  let M := max N₁ K
  have hM_sub : N₁ ≤ sub M := le_trans (le_max_left _ _) (h_sub_ge_id M)
  have hM_dist : Dist.dist (u (sub M)) (hA.ae_quot L) < ε / 2 := by
    refine lt_of_le_of_lt (h_dist_L M) ?_
    have h_pow_le : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right N₁ K)
    linarith
  refine ⟨N₁, fun m hm => ?_⟩
  calc Dist.dist (u m) (hA.ae_quot L)
      ≤ Dist.dist (u m) (u (sub M)) + Dist.dist (u (sub M)) (hA.ae_quot L) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ m hm (sub M) hM_sub) hM_dist
    _ = ε := add_halves ε

noncomputable def IsElementary.ae_elem {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : Set hA.ae_subsets := { E | ∃ F: Set A, IsElementary (Subtype.val '' F) ∧ hA.ae_quot F = E }

noncomputable def IsElementary.ae_measurable {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : Set hA.ae_subsets := { E | ∃ F: Set A, LebesgueMeasurable (Subtype.val '' F) ∧ hA.ae_quot F = E }

/-- Exercise 1.2.24(iii) (Lebesgue measure as the completion of elementary measure). -/
theorem IsElementary.measurable_eq_closure_elem {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : closure hA.ae_elem = hA.ae_measurable := by
  -- [Exercise solution]
  have hA_fin : Lebesgue_measure A < ⊤ := by
    change Lebesgue_outer_measure A < ⊤
    rw [Lebesgue_outer_measure.elementary A hA]
    exact EReal.coe_lt_top _
  apply le_antisymm
  · intro x hx
    let F := Quotient.out x
    have hF_quot : hA.ae_quot F = x := Quotient.out_eq x
    refine ⟨F, ?_, hF_quot⟩
    have hF_fin : Lebesgue_measure (Subtype.val '' F) < ⊤ :=
      lt_of_le_of_lt (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A F)) hA_fin
    have h_iff : (LebesgueMeasurable (Subtype.val '' F) ∧ Lebesgue_measure (Subtype.val '' F) < ⊤) ↔
        (∀ ε > 0, ∃ E' : Set (EuclideanSpace' d),
          IsElementary E' ∧ Lebesgue_outer_measure (_root_.symmDiff E' (Subtype.val '' F)) ≤ ε) :=
      (LebesgueMeasurable.finite_TFAE (Subtype.val '' F)).out 1 8
    have h_tfae_fwd : ∀ ε > 0, ∃ E' : Set (EuclideanSpace' d),
        IsElementary E' ∧ Lebesgue_outer_measure (_root_.symmDiff E' (Subtype.val '' F)) ≤ ε := by
      intro ε hε
      obtain ⟨ε', hε'_pos, hε'_le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (ε' : EReal) ≤ ε := by
        cases ε with
        | bot => exact absurd hε (not_lt.mpr bot_le)
        | top => exact ⟨1, one_pos, le_top⟩
        | coe r => exact ⟨r, EReal.coe_pos.mp hε, le_refl _⟩
      obtain ⟨y, hy_elem, hxy⟩ := Metric.mem_closure_iff.mp hx ε' hε'_pos
      obtain ⟨E', hE'_elem, rfl⟩ := hy_elem
      refine ⟨Subtype.val '' E', hE'_elem, ?_⟩
      have h_symm_eq : _root_.symmDiff (Subtype.val '' E') (Subtype.val '' F) = Subtype.val '' (_root_.symmDiff E' F) := by
        ext z
        simp only [Set.mem_symmDiff, Set.mem_image, Subtype.exists]
        constructor
        · rintro (⟨⟨a, haA, haE, rfl⟩, hnotF⟩ | ⟨⟨a, haA, haF, rfl⟩, hnotE⟩)
          · exact ⟨a, haA, Or.inl ⟨haE, fun haF => hnotF ⟨a, haA, haF, rfl⟩⟩, rfl⟩
          · exact ⟨a, haA, Or.inr ⟨haF, fun haE => hnotE ⟨a, haA, haE, rfl⟩⟩, rfl⟩
        · rintro ⟨a, haA, (⟨haE, haF⟩ | ⟨haF, haE⟩), rfl⟩
          · exact Or.inl ⟨⟨a, haA, haE, rfl⟩, fun ⟨b, hbA, hbF, hba⟩ => haF (by subst hba; exact hbF)⟩
          · exact Or.inr ⟨⟨a, haA, haF, rfl⟩, fun ⟨b, hbA, hbE, hba⟩ => haE (by subst hba; exact hbE)⟩
      rw [h_symm_eq]
      have h_fin_E'F : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E' F)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_of_lt hA_fin) (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A _))
      have h_ne_bot : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E' F)) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg _)
      have h_dist_eq : Dist.dist x (hA.ae_quot E') =
          (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff E' F))).toReal := by
        rw [← hF_quot, dist_comm]
        rfl
      rw [h_dist_eq] at hxy
      rw [← EReal.coe_toReal h_fin_E'F h_ne_bot]
      exact (EReal.coe_le_coe_iff.mpr (le_of_lt hxy)).trans hε'_le
    exact (h_iff.mpr h_tfae_fwd).1
  · intro x hx
    obtain ⟨F, hF_meas, rfl⟩ := hx
    have hF_fin : Lebesgue_measure (Subtype.val '' F) < ⊤ :=
      lt_of_le_of_lt (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A F)) hA_fin
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h_iff : (LebesgueMeasurable (Subtype.val '' F) ∧ Lebesgue_measure (Subtype.val '' F) < ⊤) ↔
        (∀ ε > 0, ∃ E' : Set (EuclideanSpace' d),
          IsElementary E' ∧ Lebesgue_outer_measure (_root_.symmDiff E' (Subtype.val '' F)) ≤ ε) :=
      (LebesgueMeasurable.finite_TFAE (Subtype.val '' F)).out 1 8
    have h_tfae_bwd := h_iff.mp ⟨hF_meas, hF_fin⟩
    obtain ⟨E'_set, hE'_elem, h_diff_le⟩ := h_tfae_bwd ((ε / 2 : ℝ) : EReal) (EReal.coe_pos.mpr hε2)
    let E' : Set A := { a : A | a.1 ∈ E'_set }
    have hE'_img : Subtype.val '' E' = E'_set ∩ A := by
      ext z
      simp only [E', Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨a, haA, haE, hza⟩ => hza ▸ ⟨haE, haA⟩, fun ⟨hzE, hzA⟩ => ⟨z, hzA, hzE, rfl⟩⟩
    have hE'_A_elem : IsElementary (Subtype.val '' E') := by
      rw [hE'_img]
      exact hE'_elem.inter hA
    refine ⟨hA.ae_quot E', ⟨E', hE'_A_elem, rfl⟩, ?_⟩
    have h_sub_symm : Subtype.val '' (_root_.symmDiff F E') ⊆ _root_.symmDiff E'_set (Subtype.val '' F) := by
      rintro z ⟨a, ha, rfl⟩
      rcases ha with ⟨haF, haE'⟩ | ⟨haE', haF⟩
      · refine Or.inr ⟨⟨a, haF, rfl⟩, ?_⟩
        exact fun ha_set => haE' ha_set
      · refine Or.inl ⟨haE', ?_⟩
        rintro ⟨b, hbF, hba⟩
        exact haF (Subtype.ext hba ▸ hbF)
    have h_fin_FE' : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F E')) ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_of_lt hA_fin) (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A _))
    have h_ne_bot : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F E')) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg _)
    have h_outer_le : Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F E')) ≤ ((ε / 2 : ℝ) : EReal) :=
      (Lebesgue_outer_measure.mono h_sub_symm).trans h_diff_le
    have h_real_le : (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff F E'))).toReal ≤ ε / 2 := by
      have := EReal.toReal_le_toReal h_outer_le h_ne_bot (EReal.coe_ne_top _)
      simpa using this
    exact lt_of_le_of_lt h_real_le (half_lt_self hε)

noncomputable def IsElementary.ae_measure {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: hA.ae_measurable) : ℝ := (Lebesgue_measure (Subtype.val '' E.property.choose)).toReal

noncomputable def IsElementary.ae_elem_measure {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: hA.ae_elem) : ℝ := E.property.choose_spec.1.measure

/-- Exercise 1.2.24(iv) (Lebesgue measure as the completion of elementary measure). -/
theorem IsElementary.ae_measure_eq_completion {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (m: hA.ae_subsets → ℝ) :
ContinuousOn m hA.ae_measurable ∧ (∀ (E:hA.ae_elem), m E.val = hA.ae_elem_measure E)
↔ (∀ (E:hA.ae_measurable), m E.val = hA.ae_measure E) := by
  -- [Exercise solution]
  classical
  have h_fin_S : ∀ S : Set A, Lebesgue_outer_measure (Subtype.val '' S) ≠ ⊤ := by
    intro S
    refine ne_top_of_le_ne_top ?_ (Lebesgue_outer_measure.mono (Subtype.coe_image_subset A S))
    rw [Lebesgue_outer_measure.elementary A hA]
    exact EReal.coe_ne_top _
  have h_ne_bot : ∀ S : Set (EuclideanSpace' d), Lebesgue_outer_measure S ≠ ⊥ :=
    fun S => ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (Lebesgue_outer_measure.nonneg S)
  let m₀ : hA.ae_subsets → ℝ := fun x => if hx : x ∈ hA.ae_measurable then hA.ae_measure ⟨x, hx⟩ else 0
  have hm₀_eq : ∀ (E : hA.ae_measurable), m₀ E.val = hA.ae_measure E := fun E => by
    simp only [m₀, E.2, ↓reduceDIte]
  have hm₀_lip : ∀ x y : hA.ae_subsets, x ∈ hA.ae_measurable → y ∈ hA.ae_measurable →
      |m₀ x - m₀ y| ≤ Dist.dist x y := by
    intro x y hx hy
    simp only [m₀, hx, hy, ↓reduceDIte]
    let Fx := hx.choose
    let Fy := hy.choose
    have hx_q : hA.ae_quot Fx = x := hx.choose_spec.2
    have hy_q : hA.ae_quot Fy = y := hy.choose_spec.2
    have h_one_side : ∀ (P Q : Set A),
        (Lebesgue_measure (Subtype.val '' P)).toReal - (Lebesgue_measure (Subtype.val '' Q)).toReal ≤
          (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q))).toReal := by
      intro P Q
      have h_sub : Subtype.val '' P ⊆ Subtype.val '' Q ∪ Subtype.val '' (_root_.symmDiff P Q) := by
        rintro z ⟨a, haP, rfl⟩
        by_cases haQ : a ∈ Q
        · exact Or.inl ⟨a, haQ, rfl⟩
        · exact Or.inr ⟨a, Or.inl ⟨haP, haQ⟩, rfl⟩
      have h_le : Lebesgue_measure (Subtype.val '' P) ≤
          Lebesgue_measure (Subtype.val '' Q) + Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q)) := by
        change Lebesgue_outer_measure (Subtype.val '' P) ≤
          Lebesgue_outer_measure (Subtype.val '' Q) + Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q))
        exact (Lebesgue_outer_measure.mono h_sub).trans (Lebesgue_outer_measure.union_le_add _ _)
      have h_sum_fin : Lebesgue_measure (Subtype.val '' Q) +
          Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q)) ≠ ⊤ :=
        EReal.add_ne_top (h_fin_S Q) (h_fin_S _)
      have h_real := EReal.toReal_le_toReal h_le (h_ne_bot _) h_sum_fin
      change (Lebesgue_outer_measure (Subtype.val '' P)).toReal ≤
        (Lebesgue_outer_measure (Subtype.val '' Q) + Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q))).toReal at h_real
      rw [EReal.toReal_add (h_fin_S Q) (h_ne_bot _) (h_fin_S _) (h_ne_bot _)] at h_real
      change (Lebesgue_measure (Subtype.val '' P)).toReal ≤
        (Lebesgue_measure (Subtype.val '' Q)).toReal + (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff P Q))).toReal at h_real
      linarith
    have h1 := h_one_side Fx Fy
    have h2 := h_one_side Fy Fx
    have h_dist_eq : Dist.dist x y = (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Fx Fy))).toReal := by
      rw [← hx_q, ← hy_q]; rfl
    have h_dist_eq' : Dist.dist x y = (Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Fy Fx))).toReal := by
      rw [h_dist_eq, symmDiff_comm]
    change |(Lebesgue_measure (Subtype.val '' Fx)).toReal - (Lebesgue_measure (Subtype.val '' Fy)).toReal| ≤ Dist.dist x y
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hm₀_cont : ContinuousOn m₀ hA.ae_measurable := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdy => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hm₀_lip y x hy hx) hdy
  have hm₀_elem : ∀ (E : hA.ae_elem), m₀ E.val = hA.ae_elem_measure E := by
    intro E
    let Fe := E.property.choose
    have hFe_elem : IsElementary (Subtype.val '' Fe) := E.property.choose_spec.1
    have hFe_quot : hA.ae_quot Fe = E.val := E.property.choose_spec.2
    have hE_meas : E.val ∈ hA.ae_measurable := ⟨Fe, IsElementary.measurable hFe_elem, hFe_quot⟩
    simp only [m₀, hE_meas, ↓reduceDIte]
    let Fm := hE_meas.choose
    have hFm_quot : hA.ae_quot Fm = E.val := hE_meas.choose_spec.2
    have h_null : IsNull (Subtype.val '' (_root_.symmDiff Fm Fe)) :=
      Quotient.exact (hFm_quot.trans hFe_quot.symm)
    have h_sub1 : Subtype.val '' Fm ⊆ Subtype.val '' Fe ∪ Subtype.val '' (_root_.symmDiff Fm Fe) := by
      rintro z ⟨a, haFm, rfl⟩
      by_cases haFe : a ∈ Fe
      · exact Or.inl ⟨a, haFe, rfl⟩
      · exact Or.inr ⟨a, Or.inl ⟨haFm, haFe⟩, rfl⟩
    have h_sub2 : Subtype.val '' Fe ⊆ Subtype.val '' Fm ∪ Subtype.val '' (_root_.symmDiff Fm Fe) := by
      rintro z ⟨a, haFe, rfl⟩
      by_cases haFm : a ∈ Fm
      · exact Or.inl ⟨a, haFm, rfl⟩
      · exact Or.inr ⟨a, Or.inr ⟨haFe, haFm⟩, rfl⟩
    have h_eq_meas : Lebesgue_measure (Subtype.val '' Fm) = Lebesgue_measure (Subtype.val '' Fe) := by
      change Lebesgue_outer_measure (Subtype.val '' Fm) = Lebesgue_outer_measure (Subtype.val '' Fe)
      apply le_antisymm
      · calc Lebesgue_outer_measure (Subtype.val '' Fm)
            ≤ Lebesgue_outer_measure (Subtype.val '' Fe) + Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Fm Fe)) :=
              (Lebesgue_outer_measure.mono h_sub1).trans (Lebesgue_outer_measure.union_le_add _ _)
          _ = Lebesgue_outer_measure (Subtype.val '' Fe) := by rw [h_null, add_zero]
      · calc Lebesgue_outer_measure (Subtype.val '' Fe)
            ≤ Lebesgue_outer_measure (Subtype.val '' Fm) + Lebesgue_outer_measure (Subtype.val '' (_root_.symmDiff Fm Fe)) :=
              (Lebesgue_outer_measure.mono h_sub2).trans (Lebesgue_outer_measure.union_le_add _ _)
          _ = Lebesgue_outer_measure (Subtype.val '' Fm) := by rw [h_null, add_zero]
    change (Lebesgue_measure (Subtype.val '' Fm)).toReal = hFe_elem.measure
    rw [h_eq_meas]
    change (Lebesgue_outer_measure (Subtype.val '' Fe)).toReal = hFe_elem.measure
    rw [Lebesgue_outer_measure.elementary _ hFe_elem]
    simp
  constructor
  · rintro ⟨hm_cont, hm_elem⟩ E
    have h_elem_sub : hA.ae_elem ⊆ hA.ae_measurable := by
      rintro x ⟨F, hF_elem, rfl⟩
      exact ⟨F, IsElementary.measurable hF_elem, rfl⟩
    have h_clos : E.val ∈ closure hA.ae_elem := hA.measurable_eq_closure_elem.symm ▸ E.2
    have h_seq : ∀ n : ℕ, ∃ y : hA.ae_subsets, y ∈ hA.ae_elem ∧ Dist.dist E.val y < 1 / ((n : ℝ) + 1) :=
      fun n => Metric.mem_closure_iff.mp h_clos (1 / ((n : ℝ) + 1)) (by positivity)
    let y : ℕ → hA.ae_subsets := fun n => (h_seq n).choose
    have hy_elem : ∀ n, y n ∈ hA.ae_elem := fun n => (h_seq n).choose_spec.1
    have hy_dist : ∀ n, Dist.dist (y n) E.val < 1 / ((n : ℝ) + 1) := fun n => by
      rw [dist_comm]; exact (h_seq n).choose_spec.2
    have hy_tendsto : Filter.Tendsto y Filter.atTop (nhds E.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => lt_trans (hy_dist n) (lt_of_le_of_lt ?_ hN)⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hy_within : Filter.Tendsto y Filter.atTop (nhdsWithin E.val hA.ae_measurable) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tendsto
        (Filter.Eventually.of_forall fun n => h_elem_sub (hy_elem n))
    have hm_tendsto : Filter.Tendsto (m ∘ y) Filter.atTop (nhds (m E.val)) :=
      (hm_cont E.val E.2).tendsto.comp hy_within
    have hm₀_tendsto : Filter.Tendsto (m₀ ∘ y) Filter.atTop (nhds (m₀ E.val)) :=
      (hm₀_cont E.val E.2).tendsto.comp hy_within
    have hm_eq_seq : m ∘ y = m₀ ∘ y := by
      ext n
      exact (hm_elem ⟨y n, hy_elem n⟩).trans (hm₀_elem ⟨y n, hy_elem n⟩).symm
    rw [hm_eq_seq] at hm_tendsto
    exact (tendsto_nhds_unique hm_tendsto hm₀_tendsto).trans (hm₀_eq E)
  · intro hm_eq
    constructor
    · refine hm₀_cont.congr ?_
      intro x hx
      exact (hm_eq ⟨x, hx⟩).trans (hm₀_eq ⟨x, hx⟩).symm
    · intro E
      have hE_meas : E.val ∈ hA.ae_measurable := by
        obtain ⟨F, hF_elem, hFq⟩ := E.2
        exact ⟨F, IsElementary.measurable hF_elem, hFq⟩
      exact (hm_eq ⟨E.val, hE_meas⟩).trans ((hm₀_eq ⟨E.val, hE_meas⟩).symm.trans (hm₀_elem E))

noncomputable abbrev IsCurve {d:ℕ} (C: Set (EuclideanSpace' d)) : Prop := ∃ (a b:ℝ) (γ: ℝ → EuclideanSpace' d), C = γ '' (Set.Icc a b) ∧ ContDiffOn ℝ 1 γ (Set.Icc a b)

/-- Exercise 1.2.25(i) -/
theorem IsCurve.null {d:ℕ} (hd: d ≥ 2) {C: Set (EuclideanSpace' d)} (hC: IsCurve C) : IsNull C := by
  -- [Exercise solution]
  obtain ⟨a, b, γ, rfl, hγ⟩ := hC
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h_cont_deriv : ContinuousOn (fun t => ‖fderivWithin ℝ γ (Set.Icc a b) t‖) (Set.Icc a b) :=
      (ContDiffOn.continuousOn_fderivWithin hγ (uniqueDiffOn_Icc hab) le_rfl).norm
    have h_bdd : BddAbove ((fun t => ‖fderivWithin ℝ γ (Set.Icc a b) t‖) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn h_cont_deriv).bddAbove
    obtain ⟨M₀, hM₀⟩ := h_bdd
    let M := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    have h_deriv_le : ∀ t ∈ Set.Icc a b, ‖fderivWithin ℝ γ (Set.Icc a b) t‖ + 1 / 2 ≤ M := fun t ht => by
      have h1 : ‖fderivWithin ℝ γ (Set.Icc a b) t‖ ≤ M₀ := hM₀ ⟨t, ht, rfl⟩
      linarith [le_max_left M₀ 0]
    have h_diff : DifferentiableOn ℝ γ (Set.Icc a b) := ContDiffOn.differentiableOn hγ (by simp)
    have h_lip_le : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → ‖γ y - γ x‖ ≤ M * (y - x) := by
      intro x y hx hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · simp
      let S : Set ℝ := { z ∈ Set.Icc x y | ‖γ z - γ x‖ ≤ M * (z - x) }
      have hxS : x ∈ S := ⟨⟨le_rfl, le_of_lt hxy_lt⟩, by simp⟩
      have hS_ne : S.Nonempty := ⟨x, hxS⟩
      have hS_bdd : BddAbove S := ⟨y, fun z hz => hz.1.2⟩
      let c := sSup S
      have hc_ge : x ≤ c := le_csSup hS_bdd hxS
      have hc_le : c ≤ y := csSup_le hS_ne (fun z hz => hz.1.2)
      have hc_ab : c ∈ Set.Icc a b := ⟨le_trans hx.1 hc_ge, le_trans hc_le hy.2⟩
      have hcS : c ∈ S := by
        refine ⟨⟨hc_ge, hc_le⟩, ?_⟩
        by_cases hxc : x = c
        · rw [← hxc]; simp
        have hxc_lt : x < c := lt_of_le_of_ne hc_ge hxc
        have hz_ex : ∀ n : ℕ, ∃ z ∈ S, max x (c - 1 / ((n : ℝ) + 1)) < z := by
          intro n
          apply exists_lt_of_lt_csSup hS_ne
          rw [max_lt_iff]
          exact ⟨hxc_lt, sub_lt_self c (by positivity)⟩
        let z : ℕ → ℝ := fun n => (hz_ex n).choose
        have hz_mem : ∀ n, z n ∈ S := fun n => (hz_ex n).choose_spec.1
        have hz_gt : ∀ n : ℕ, max x (c - 1 / ((n : ℝ) + 1)) < z n := fun n => (hz_ex n).choose_spec.2
        have hz_le_c : ∀ n, z n ≤ c := fun n => le_csSup hS_bdd (hz_mem n)
        have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds c) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hz_le_c n)), neg_sub]
          have h1 : c - 1 / ((n : ℝ) + 1) < z n := lt_of_le_of_lt (le_max_right _ _) (hz_gt n)
          have h2 : 1 / ((n : ℝ) + 1) < ε := lt_of_le_of_lt
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
          linarith
        have hz_within : Filter.Tendsto z Filter.atTop (nhdsWithin c (Set.Icc a b)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
            (Filter.Eventually.of_forall fun n => ⟨le_trans hx.1 (hz_mem n).1.1, le_trans (hz_mem n).1.2 hy.2⟩)
        have hγ_cont : Filter.Tendsto (fun n => ‖γ (z n) - γ x‖) Filter.atTop (nhds ‖γ c - γ x‖) :=
          ((hγ.continuousOn c hc_ab).tendsto.comp hz_within).sub tendsto_const_nhds |>.norm
        have hR_tendsto : Filter.Tendsto (fun n => M * (z n - x)) Filter.atTop (nhds (M * (c - x))) :=
          tendsto_const_nhds.mul (hz_tendsto.sub tendsto_const_nhds)
        exact le_of_tendsto_of_tendsto hγ_cont hR_tendsto
          (Filter.Eventually.of_forall fun n => (hz_mem n).2)
      by_contra h_not
      have hcy : c < y := lt_of_le_of_ne hc_le (fun h_eq => h_not (h_eq ▸ hcS.2))
      have h_o := (h_diff c hc_ab).hasFDerivWithinAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_o
      obtain ⟨δ, hδ_pos, hδ⟩ := h_o
      let z := min y (c + δ / 2)
      have hcz : c < z := lt_min hcy (by linarith)
      have hzy : z ≤ y := min_le_left _ _
      have hz_ab : z ∈ Set.Icc a b := ⟨le_trans hx.1 (le_trans hc_ge (le_of_lt hcz)), le_trans hzy hy.2⟩
      have hz_ball : Dist.dist z c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcz)]
        have : z ≤ c + δ / 2 := min_le_right _ _
        linarith
      have h_loc := hδ hz_ball hz_ab
      have h_fderiv_le : ‖(fderivWithin ℝ γ (Set.Icc a b) c) (z - c)‖ ≤
          ‖fderivWithin ℝ γ (Set.Icc a b) c‖ * (z - c) := by
        have := ContinuousLinearMap.le_opNorm (fderivWithin ℝ γ (Set.Icc a b) c) (z - c)
        rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hcz)] at this
      have h_zc_le : ‖γ z - γ c‖ ≤ M * (z - c) := by
        have h_tri : ‖γ z - γ c‖ ≤
            ‖γ z - γ c - (fderivWithin ℝ γ (Set.Icc a b) c) (z - c)‖ +
              ‖(fderivWithin ℝ γ (Set.Icc a b) c) (z - c)‖ := by
          simpa using norm_add_le (γ z - γ c - (fderivWithin ℝ γ (Set.Icc a b) c) (z - c))
            ((fderivWithin ℝ γ (Set.Icc a b) c) (z - c))
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hcz)] at h_loc
        have hM_bound := h_deriv_le c hc_ab
        nlinarith [sub_pos.mpr hcz]
      have hzS : z ∈ S := by
        refine ⟨⟨le_trans hc_ge (le_of_lt hcz), hzy⟩, ?_⟩
        have h_tri : ‖γ z - γ x‖ ≤ ‖γ z - γ c‖ + ‖γ c - γ x‖ := by
          simpa using norm_add_le (γ z - γ c) (γ c - γ x)
        have hc_bound := hcS.2
        linarith
      exact not_lt_of_ge (le_csSup hS_bdd hzS) hcz
    have h_lip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ t - γ s‖ ≤ M * |t - s| := by
      intro s hs t ht
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact h_lip_le hs ht hst
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact h_lip_le ht hs hts
    show Lebesgue_outer_measure (γ '' Set.Icc a b) = 0
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    rw [zero_add]
    let L := b - a
    have hL_pos : 0 < L := sub_pos.mpr hab
    let C_vol := (M * L) ^ d
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (C_vol / ε)
    have hN_pos : 0 < N := by
      by_contra h0
      have : N = 0 := by omega
      subst this
      simp only [Nat.cast_zero] at hN_gt
      have : 0 ≤ C_vol / ε := div_nonneg (pow_nonneg (mul_nonneg (le_of_lt hM_pos) (le_of_lt hL_pos)) d) (le_of_lt hε)
      linarith
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let h_step := L / (N : ℝ)
    let mid : Fin N → ℝ := fun k => a + ((k : ℝ) + 1 / 2) * h_step
    let r_rad := M * h_step / 2
    have hr_nn : 0 ≤ r_rad := by dsimp [r_rad, h_step]; positivity
    let Q : Fin N → Box d := fun k =>
      { side := fun i => BoundedInterval.Icc (γ (mid k) i - r_rad) (γ (mid k) i + r_rad) }
    have h_cov : γ '' Set.Icc a b ⊆ ⋃ k : Fin N, (Q k).toSet := by
      rintro y ⟨t, ht, rfl⟩
      have hk_ex : ∃ k : Fin N, a + (k : ℝ) * h_step ≤ t ∧ t ≤ a + ((k : ℝ) + 1) * h_step := by
        let s_val := (t - a) * (N : ℝ) / L
        have hs_nn : 0 ≤ s_val := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hN_real_pos)) (le_of_lt hL_pos)
        have hs_le : s_val ≤ (N : ℝ) := by
          dsimp [s_val]
          rw [div_le_iff₀ hL_pos]
          have : t - a ≤ L := by linarith [ht.2]
          nlinarith
        by_cases hs_eq : s_val = (N : ℝ)
        · refine ⟨⟨N - 1, Nat.sub_lt hN_pos one_pos⟩, ?_, ?_⟩
          · have ht_eq : t = b := by
              have : (t - a) * (N : ℝ) = (N : ℝ) * L := by
                have := (div_eq_iff (ne_of_gt hL_pos)).mp hs_eq
                linarith
              have : t - a = L := mul_right_cancel₀ (ne_of_gt hN_real_pos) (by linarith)
              linarith
            have h_cast : ((⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ : Fin N) : ℝ) = (N : ℝ) - 1 := by
              change ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1
              rw [Nat.cast_sub hN_pos]; push_cast; rfl
            rw [h_cast, ht_eq]
            have : ((N : ℝ) - 1) * h_step ≤ L := by
              dsimp [h_step]
              rw [mul_div_assoc', div_le_iff₀ hN_real_pos]
              nlinarith
            linarith
          · have h_cast : ((⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ : Fin N) : ℝ) + 1 = (N : ℝ) := by
              change ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ)
              rw [Nat.cast_sub hN_pos]; push_cast; ring
            rw [h_cast]
            have : (N : ℝ) * h_step = L := by dsimp [h_step]; field_simp
            rw [this]; linarith [ht.2]
        · have hs_lt : s_val < (N : ℝ) := lt_of_le_of_ne hs_le hs_eq
          have hfl_lt : ⌊s_val⌋₊ < N := by rw [Nat.floor_lt hs_nn]; exact hs_lt
          refine ⟨⟨⌊s_val⌋₊, hfl_lt⟩, ?_, ?_⟩
          · have h1 : (⌊s_val⌋₊ : ℝ) ≤ s_val := Nat.floor_le hs_nn
            have h_mul : (⌊s_val⌋₊ : ℝ) * L ≤ (t - a) * (N : ℝ) := by
              dsimp [s_val] at h1
              have := mul_le_mul_of_nonneg_right h1 (le_of_lt hL_pos)
              rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at this
            have h_div : ((⟨⌊s_val⌋₊, hfl_lt⟩ : Fin N) : ℝ) * h_step ≤ t - a := by
              change (⌊s_val⌋₊ : ℝ) * (L / (N : ℝ)) ≤ t - a
              rw [mul_div_assoc', div_le_iff₀ hN_real_pos]
              exact h_mul
            linarith
          · have h2 : s_val < (⌊s_val⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s_val
            have h_mul : (t - a) * (N : ℝ) ≤ ((⌊s_val⌋₊ : ℝ) + 1) * L := by
              dsimp [s_val] at h2
              have := mul_le_mul_of_nonneg_right (le_of_lt h2) (le_of_lt hL_pos)
              rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at this
            have h_div : t - a ≤ (((⟨⌊s_val⌋₊, hfl_lt⟩ : Fin N) : ℝ) + 1) * h_step := by
              change t - a ≤ ((⌊s_val⌋₊ : ℝ) + 1) * (L / (N : ℝ))
              rw [mul_div_assoc', le_div_iff₀ hN_real_pos]
              exact h_mul
            linarith
      obtain ⟨k, hk1, hk2⟩ := hk_ex
      refine Set.mem_iUnion.mpr ⟨k, fun i => ?_⟩
      have hmid_mem : mid k ∈ Set.Icc a b := by
        dsimp [mid]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        have h1 : 0 ≤ ((k : ℝ) + 1 / 2) * h_step := by dsimp [h_step]; positivity
        have h2 : ((k : ℝ) + 1 / 2) * h_step ≤ L := by
          have : ((k : ℝ) + 1 / 2) * h_step ≤ (N : ℝ) * h_step :=
            mul_le_mul_of_nonneg_right (by linarith) (by dsimp [h_step]; positivity)
          have hNL : (N : ℝ) * h_step = L := by dsimp [h_step]; field_simp
          linarith
        exact ⟨by linarith, by linarith⟩
      have h_t_mid : |t - mid k| ≤ h_step / 2 := by
        dsimp [mid]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h_norm_le : |γ t i - γ (mid k) i| ≤ r_rad := by
        have h_coord : |γ t i - γ (mid k) i| ≤ ‖γ t - γ (mid k)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t - γ (mid k)) i
        exact h_coord.trans ((h_lip (mid k) hmid_mem t ht).trans
          (mul_le_mul_of_nonneg_left h_t_mid (le_of_lt hM_pos) |>.trans_eq (by dsimp [r_rad]; ring)))
      simp only [Q, BoundedInterval.set_Icc, Set.mem_Icc]
      have := abs_le.mp h_norm_le
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have h_vol_Q : ∀ k : Fin N, |Q k|ᵥ = (M * h_step) ^ d := by
      intro k
      simp only [Q, Box.volume, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
      have h_len : ∀ i : Fin d, max ((γ (mid k) i + r_rad) - (γ (mid k) i - r_rad)) 0 = M * h_step := by
        intro i
        have hdiff : (γ (mid k) i + r_rad) - (γ (mid k) i - r_rad) = M * h_step := by
          dsimp [r_rad]; ring
        rw [hdiff, max_eq_left (by dsimp [h_step]; positivity)]
      simp_rw [h_len, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_sum_le : (∑ k : Fin N, (|Q k|ᵥ : EReal)) ≤ (ε : EReal) := by
      rw [← EReal.coe_finset_sum (fun _ _ => Box.volume_nonneg _)]
      apply EReal.coe_le_coe_iff.mpr
      simp_rw [h_vol_Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1 : 1 ≤ d - 1 := by omega
      have h_pow_split : (M * h_step) ^ d = C_vol / (N : ℝ) ^ d := by
        dsimp [C_vol, h_step]
        rw [← mul_div_assoc, div_pow]
      have h_N_pow : (N : ℝ) * (C_vol / (N : ℝ) ^ d) = C_vol / (N : ℝ) ^ (d - 1) := by
        have hd_eq : d = 1 + (d - 1) := by omega
        calc (N : ℝ) * (C_vol / (N : ℝ) ^ d)
            = (N : ℝ) * (C_vol / ((N : ℝ) * (N : ℝ) ^ (d - 1))) := by
              conv_lhs => rhs; rhs; rw [hd_eq, pow_add, pow_one]
          _ = C_vol / (N : ℝ) ^ (d - 1) := by field_simp
      have h_N_le_pow : (N : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
        calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by exact_mod_cast hN_pos) hd1
      have h_err_le : C_vol / (N : ℝ) ^ (d - 1) ≤ ε := by
        have hC_nn : 0 ≤ C_vol := pow_nonneg (mul_nonneg (le_of_lt hM_pos) (le_of_lt hL_pos)) d
        have h1 : C_vol / (N : ℝ) ≤ ε := by
          rw [div_le_iff₀ hN_real_pos]
          have := (div_lt_iff₀ hε).mp hN_gt
          linarith
        exact (div_le_div_of_nonneg_left hC_nn hN_real_pos h_N_le_pow).trans h1
      rw [h_pow_split, h_N_pow]
      exact h_err_le
    calc Lebesgue_outer_measure (γ '' Set.Icc a b)
        ≤ Lebesgue_outer_measure (⋃ k : Fin N, (Q k).toSet) := Lebesgue_outer_measure.mono h_cov
      _ ≤ ∑ k : Fin N, Lebesgue_outer_measure (Q k).toSet := Lebesgue_outer_measure.finite_union_le _
      _ = ∑ k : Fin N, (|Q k|ᵥ : EReal) := by
          congr 1; ext k
          rw [Lebesgue_outer_measure.elementary _ (IsElementary.box (Q k)), IsElementary.measure_of_box]
      _ ≤ (ε : EReal) := h_sum_le
  · have h_sub : γ '' Set.Icc a a = {γ a} := by simp
    show Lebesgue_outer_measure (γ '' Set.Icc a a) = 0
    rw [h_sub]
    exact Countable.Lebesgue_measure (by omega) (Set.countable_singleton (γ a))
  · have h_emp : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hba
    show Lebesgue_outer_measure (γ '' Set.Icc a b) = 0
    rw [h_emp, Set.image_empty]
    exact Lebesgue_outer_measure.of_empty d

example : ∃ (d:ℕ) (C: Set (EuclideanSpace' d)) (hC: IsCurve C), ¬ IsNull C := by
  -- [Exercise solution]
  let v₁ : EuclideanSpace' 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  let γ : ℝ → EuclideanSpace' 1 := fun t => t • v₁
  let L : ℝ →L[ℝ] EuclideanSpace' 1 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v₁
  have h_fderiv : fderiv ℝ L = fun _ => L := by
    ext t v; simp [L.hasFDerivAt.fderiv]
  have h_cont_all : ContDiff ℝ 1 L :=
    contDiff_one_iff_fderiv.mpr ⟨L.differentiable, by rw [h_fderiv]; exact continuous_const⟩
  have h_cont : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := h_cont_all.contDiffOn
  have hC : IsCurve (γ '' Set.Icc 0 1) := ⟨0, 1, γ, rfl, h_cont⟩
  refine ⟨1, γ '' Set.Icc 0 1, hC, ?_⟩
  let B : Box 1 := { side := fun _ => BoundedInterval.Icc 0 1 }
  have h_eq : γ '' Set.Icc 0 1 = B.toSet := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Box.mem_toSet, B, BoundedInterval.set_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      simpa [γ, v₁] using ht
    · intro hx
      refine ⟨x 0, hx 0, ?_⟩
      apply PiLp.ext; intro i; fin_cases i; simp [γ, v₁]
  intro h_null
  change Lebesgue_outer_measure (γ '' Set.Icc 0 1) = 0 at h_null
  rw [h_eq, Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box] at h_null
  have h_vol : |B|ᵥ = 1 := by simp [B, Box.volume, BoundedInterval.length]
  rw [h_vol, EReal.coe_one] at h_null
  exact one_ne_zero h_null

/-- Exercise 1.2.25 -/
example {d:ℕ} (hd: d ≥ 2) : ¬ ∃ C: ℕ → Set (EuclideanSpace' d), (∀ n, IsCurve (C n)) ∧ (⋃ n, C n = (Box.unit_cube d).toSet) := by
  -- [Exercise solution]
  rintro ⟨C, hC_curve, hC_un⟩
  have h_un_null : IsNull (⋃ n, C n) := by
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (⋃ n, C n)
        ≤ ∑' n, Lebesgue_outer_measure (C n) := Lebesgue_outer_measure.union_le C
      _ = ∑' _n : ℕ, (0 : EReal) := by
          congr 1; ext n; exact IsCurve.null hd (hC_curve n)
      _ = 0 := tsum_zero
  rw [hC_un] at h_un_null
  change Lebesgue_outer_measure (Box.unit_cube d).toSet = 0 at h_un_null
  rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box] at h_un_null
  have h_vol : |Box.unit_cube d|ᵥ = 1 := by simp [Box.volume]
  rw [h_vol, EReal.coe_one] at h_un_null
  exact one_ne_zero h_un_null
