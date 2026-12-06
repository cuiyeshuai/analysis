import Mathlib.Tactic
import Analysis.Section_6_4
import Analysis.Section_7_4
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analysis I, Section 7.5: The root and ratio tests

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- The root and ratio tests/

A point that is only implicitly stated in the text is that for the root and ratio tests, the lim inf and lim sup should be interpreted within the extended reals.  The Lean formalizations below make this point more explicit.

-/

namespace Chapter7

open Filter Real EReal

/-- Theorem 7.5.1(a) (Root test).  A technical condition is needed to ensure the limsup is finite. -/
theorem Series.root_test_pos {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) < 1) : s.absConverges := by
    -- This proof is written to follow the structure of the original text.
    set α':EReal := atTop.limsup (fun n ↦ ↑(|s.seq n|^(1/(n:ℝ)):ℝ))
    have hpos : 0 ≤ α' := by
      apply le_limsup_of_frequently_le (Frequently.of_forall _) (by isBoundedDefault)
      intros; positivity
    set α := α'.toReal
    have hαα' : α' = α := by
      symm; apply coe_toReal
      . contrapose! h; simp [h]
      contrapose! hpos; simp [hpos]
    rw [hαα'] at h hpos; norm_cast at h hpos
    set ε := (1-α)/2
    have hε : 0 < ε := by simp [ε]; linarith
    have hε' : α' < (α+ε:ℝ) := by rw [hαα', EReal.coe_lt_coe_iff]; linarith
    have hα : α + ε < 1 := by simp [ε]; linarith
    have hα' : 0 < α + ε := by linarith
    have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
    rw [eventually_atTop] at this
    obtain ⟨N', hN⟩ := this; set N := max N' (max s.m 1)
    have (n:ℤ) (hn: n ≥ N) : |s.seq n| ≤ (α + ε)^n := by
      have : n ≥ N' := by omega
      have npos : 0 < n := by omega
      specialize hN n this
      rw [EReal.coe_lt_coe_iff] at hN
      calc
        _ = (|s.seq n|^(1/(n:ℝ)))^n := by
          rw [←rpow_intCast, ←rpow_mul (by positivity)]
          symm; convert rpow_one _; field_simp
        _ ≤ _ := by
          convert pow_le_pow_left₀ (by positivity) (le_of_lt hN) n.toNat
          all_goals convert zpow_natCast _ _; omega
    set k := (N - s.m).toNat
    have hNk : N = s.m + k := by omega
    have hgeom : (fun n ↦ (α+ε) ^ n : Series).converges := by
      simp [converges_geom_iff, abs_of_pos hα', hα]
    rw [converges_from _ N.toNat] at hgeom
    have : (s.from N).absConverges := by
      apply (converges_of_le _ _ hgeom).1
      . simp; omega
      intro n hn; simp at hn
      have hn' : n ≥ 0 := by omega
      simp [hn.1, hn.2, hn']
      convert this n hn.2; symm; convert zpow_natCast _ _; omega
    unfold absConverges at this ⊢
    rw [converges_from _ k]; convert this; simp; refine ⟨ by omega, ?_ ⟩
    ext n
    by_cases hnm : n ≥ s.m <;> simp [hnm]
    by_cases hn: n ≥ N <;> simp [hn] <;> grind


/-- Theorem 7.5.1(b) (Root test) -/
theorem Series.root_test_neg {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) > 1) : s.diverges := by
    -- This proof is written to follow the structure of the original text.
    apply frequently_lt_of_lt_limsup (by isBoundedDefault) at h
    apply diverges_of_nodecay
    by_contra this; rw [LinearOrderedAddCommGroup.tendsto_nhds] at this; specialize this 1 (by positivity)
    obtain ⟨n, hn, hs, hs'⟩ := (h.and_eventually this).forall_exists_of_atTop 1
    simp at hs'; replace hs' := rpow_lt_one ?_ hs' (?_:0 < 1/(n:ℝ)) <;> try positivity
    rw [show (1:EReal) = (1:ℝ) by simp, EReal.coe_lt_coe_iff] at hs
    linarith

/-- Theorem 7.5.1(c) (Root test) / Exercise 7.5.3 -/
theorem Series.root_test_inconclusive: ∃ s:Series,
  atTop.Tendsto (fun n ↦ |s.seq n|^(1/(n:ℝ))) (nhds 1) ∧ s.diverges := by
  -- [Exercise solution]
  refine ⟨((fun _ : ℕ ↦ (1 : ℝ)) : Series), ?_, Series.example_7_2_7⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  simp [hn]

/-- Theorem 7.5.1 (Root test) / Exercise 7.5.3 -/
theorem Series.root_test_inconclusive' : ∃ s:Series,
  atTop.Tendsto (fun n ↦ |s.seq n|^(1/(n:ℝ))) (nhds 1) ∧ s.absConverges := by
  -- [Exercise solution]
  set s : Series := Series.mk' (m := 1) (fun n ↦ 1 / (n : ℝ) ^ (2 : ℝ))
  refine ⟨s, ?_, ?_⟩
  · have hnat : atTop.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N', hN'⟩ := exists_nat_ge (2 / ε ^ 2 + 2)
      refine ⟨max N' 2, fun n hn ↦ ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_max_right N' 2) hn
      have hnN : N' ≤ n := le_trans (le_max_left N' 2) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_ge : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      set δ : ℝ := (n : ℝ) ^ (1 / (n : ℝ)) - 1
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr (one_le_rpow hn1_ge (by positivity))
      have hpow_eq : (δ + 1) ^ n = (n : ℝ) := by
        have hsum : δ + 1 = (n : ℝ) ^ (1 / (n : ℝ)) := by ring
        rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        have hmul : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
        rw [hmul, Real.rpow_one]
      have hbin : δ ^ 2 * ((n.choose 2 : ℕ) : ℝ) ≤ (δ + 1) ^ n := by
        rw [add_pow]
        have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun m ↦ δ ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
          (fun m _ ↦ by positivity) hmem
        simpa using hle
      have hchoose : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hnat_ch : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
          omega
        have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat_ch
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        exact hcast
      have hδ2 : δ ^ 2 * ((n : ℝ) - 1) ≤ 2 := by
        have h1 : δ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) := by
          calc δ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))
              = δ ^ 2 * ((2 : ℝ) * (n.choose 2 : ℝ)) := by rw [hchoose]
            _ = 2 * (δ ^ 2 * (n.choose 2 : ℝ)) := by ring
            _ ≤ 2 * (δ + 1) ^ n := by linarith [hbin]
            _ = 2 * (n : ℝ) := by rw [hpow_eq]
        have h2 : (n : ℝ) * (δ ^ 2 * ((n : ℝ) - 1)) ≤ (n : ℝ) * 2 := by linarith
        exact le_of_mul_le_mul_left h2 hn_pos
      have hn_sub : 2 / ε ^ 2 < (n : ℝ) - 1 := by
        have hN'_real : 2 / ε ^ 2 + 2 ≤ (n : ℝ) := le_trans hN' (by exact_mod_cast hnN)
        linarith
      have hδ_lt : δ < ε := by
        have hsq : δ ^ 2 < ε ^ 2 := by
          have hmul : δ ^ 2 * (2 / ε ^ 2) ≤ δ ^ 2 * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hn_sub.le (sq_nonneg δ)
          have hstrict : δ ^ 2 * (2 / ε ^ 2) < 2 := by
            by_cases hδz : δ = 0
            · simp [hδz]
            · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hn_sub (sq_pos_of_ne_zero hδz)) hδ2
          nlinarith [sq_pos_of_pos hε, div_mul_cancel₀ (2 : ℝ) (sq_pos_of_pos hε).ne']
        nlinarith
      rw [Real.dist_eq, abs_of_nonneg hδ0]
      exact hδ_lt
    have hroot : atTop.Tendsto (fun n : ℤ ↦ (n : ℝ) ^ (1 / (n : ℝ))) (nhds 1) := by
      have htoNat : atTop.Tendsto (fun n : ℤ ↦ n.toNat) atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
      refine (hnat.comp htoNat).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
      have hcast : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
      simp only [Function.comp_def, hcast]
    have hpow : atTop.Tendsto (fun n : ℤ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ (-2 : ℝ)) (nhds (1 ^ (-2 : ℝ))) :=
      (continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp hroot
    rw [Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℤ)] with n hn
    have hn0 : 0 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcast : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hseq : |s.seq n| = (n : ℝ) ^ (-2 : ℝ) := by
      simp [s, hn, Real.rpow_neg hn_pos.le, one_div]
    rw [hseq, ← Real.rpow_mul hn_pos.le, mul_comm, Real.rpow_mul hn_pos.le]
  · have hs_abs : s.abs = s := by
      ext n
      · rfl
      · by_cases hn : 1 ≤ n
        · simp [s, hn]
        · simp [s, hn]
    rw [Series.absConverges, hs_abs]
    exact (Series.converges_qseries 2 (by norm_num)).mpr (by norm_num)

/-- Lemma 7.5.2 / Exercise 7.5.1 -/
theorem Series.ratio_ineq {c:ℤ → ℝ} (m:ℤ) (hpos: ∀ n ≥ m, c n > 0) :
  atTop.liminf (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) ≤
    atTop.liminf (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.liminf (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.limsup (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑(c (n+1) / c n:ℝ))
    := by
  -- This proof is written to follow the structure of the original text.
  refine ⟨ ?_, liminf_le_limsup ?_ ?_, ?_ ⟩ <;> try isBoundedDefault
  . -- [Exercise solution]
    have hliminf_nonneg : 0 ≤ atTop.liminf (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) := by
      apply le_liminf_of_le (by isBoundedDefault)
      rw [eventually_atTop]
      refine ⟨m, fun n hn ↦ ?_⟩
      have hcn := hpos n hn
      exact EReal.coe_nonneg.mpr (by positivity)
    apply le_of_forall_lt_imp_le_of_dense
    intro y hy
    by_cases hy0 : y ≤ 0
    · exact hy0.trans hliminf_nonneg
    have hy_pos : 0 < y := lt_of_not_ge hy0
    have hy_top : y < ⊤ := lt_of_lt_of_le hy le_top
    have hy_ne_bot : y ≠ ⊥ := by
      intro h
      simp [h] at hy_pos
    have hy_coe : y = (y.toReal : EReal) := (coe_toReal hy_top.ne hy_ne_bot).symm
    set r := y.toReal
    have hr_pos : 0 < r := by
      rw [hy_coe] at hy_pos
      exact EReal.coe_pos.mp hy_pos
    have hr_lt : (r : EReal) < atTop.liminf (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) := by
      rwa [← hy_coe]
    have hev := eventually_lt_of_lt_liminf hr_lt (by isBoundedDefault)
    rw [eventually_atTop] at hev
    obtain ⟨N', hN⟩ := hev
    set N := max N' (max m 1)
    have hratio (n:ℤ) (hn: n ≥ N) : r ≤ c (n+1) / c n := by
      have hn' : n ≥ N' := by omega
      have := hN n hn'
      rw [EReal.coe_lt_coe_iff] at this
      exact le_of_lt this
    set B := c N * r ^ (-N)
    have hB : 0 < B := by
      have hcN := hpos N (by omega)
      positivity
    have hbound (n:ℤ) (hn: n ≥ N) : B * r ^ n ≤ c n := by
      have hnat : ∀ k : ℕ, B * r ^ (N + k) ≤ c (N + k) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          rw [mul_assoc, ← zpow_add₀ hr_pos.ne', neg_add_cancel, zpow_zero, mul_one]
        | succ k ih =>
          have hkN : N + k ≥ N := by omega
          have hck := hpos (N + k) (by omega)
          have hck1 := hpos ((N + k : ℤ) + 1) (by omega)
          have hrat := hratio (N + k) hkN
          have hpow : (N : ℤ) + (k + 1 : ℕ) = (N + k : ℤ) + 1 := by omega
          rw [hpow]
          calc B * r ^ ((N + k : ℤ) + 1)
              = r * (B * r ^ (N + k : ℤ)) := by rw [zpow_add_one₀ hr_pos.ne']; ring
            _ ≤ (c ((N + k : ℤ) + 1) / c (N + k)) * c (N + k) :=
              mul_le_mul hrat ih (by positivity) (by positivity)
            _ = c ((N + k : ℤ) + 1) := div_mul_cancel₀ _ hck.ne'
      set k := (n - N).toNat
      have hn_eq : n = N + k := by omega
      rw [hn_eq]
      exact hnat k
    have hbound_root (n:ℤ) (hn: n ≥ N) : ((B^(1/(n:ℝ)) * r : ℝ) : EReal) ≤ (((c n)^(1/(n:ℝ)):ℝ):EReal) := by
      rw [EReal.coe_le_coe_iff]
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc B ^ (1 / (n : ℝ)) * r
          = B ^ (1 / (n : ℝ)) * (r ^ n) ^ (1 / (n : ℝ)) := by
            congr 1
            rw [← rpow_intCast, ← rpow_mul hr_pos.le]
            symm; convert rpow_one r; field_simp
        _ = (B * r ^ n) ^ (1 / (n : ℝ)) := (mul_rpow hB.le (by positivity)).symm
        _ ≤ (c n) ^ (1 / (n : ℝ)) := rpow_le_rpow (by positivity) (hbound n hn) (by positivity)
    have h1 : Tendsto (fun n:ℤ ↦ (n:ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
    have h2 : Tendsto (fun n:ℤ ↦ B ^ (n:ℝ)⁻¹) atTop (nhds 1) := by
      have := ((continuous_const_rpow (a := B) hB.ne').tendsto 0).comp h1
      simpa [Function.comp_def] using this
    have h3 : Tendsto (fun n:ℤ ↦ B ^ (1 / (n:ℝ)) * r) atTop (nhds r) := by
      have h3' : Tendsto (fun n:ℤ ↦ B ^ (n:ℝ)⁻¹ * r) atTop (nhds (1 * r)) := h2.mul_const r
      rw [one_mul] at h3'
      refine h3'.congr (fun n ↦ ?_)
      simp only [one_div]
    have h4 : Tendsto (fun n:ℤ ↦ ((B ^ (1 / (n:ℝ)) * r : ℝ) : EReal)) atTop (nhds ((r : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp h3
    have hlim : atTop.liminf (fun n:ℤ ↦ ((B^(1/(n:ℝ)) * r : ℝ) : EReal)) = ((r : ℝ) : EReal) :=
      Tendsto.liminf_eq h4
    calc y = ((r : ℝ) : EReal) := hy_coe
      _ = atTop.liminf (fun n:ℤ ↦ ((B^(1/(n:ℝ)) * r : ℝ) : EReal)) := hlim.symm
      _ ≤ atTop.liminf (fun n:ℤ ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) := by
        apply liminf_le_liminf <;> try isBoundedDefault
        rw [eventually_atTop]
        exact ⟨N, hbound_root⟩
  set L' := limsup (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) .atTop
  by_cases hL : L' = ⊤; · rw [hL]; exact le_top
  have hL'pos : 0 ≤ L' := by
    apply le_limsup_of_frequently_le'
    rw [frequently_atTop]
    intro N; use max N m, by omega
    have hpos1 := hpos (max N m) (by omega)
    have hpos2 := hpos ((max N m)+1) (by omega)
    positivity
  have why : L' ≠ ⊥ := by
    -- [Exercise solution]
    intro h
    simp [h] at hL'pos
  set L := L'.toReal
  have hL' : L' = L := (coe_toReal hL why).symm
  have hLpos : 0 ≤ L := by rw [hL'] at hL'pos; norm_cast at hL'pos
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy' : y = ⊤; · simp [hy']
  have : y = y.toReal := by symm; apply coe_toReal hy'; contrapose! hy; simp [hy]
  rw [this, hL', EReal.coe_lt_coe_iff] at hy
  set ε := y.toReal - L
  have hε : 0 < ε := by grind
  replace this : y = (L+ε:ℝ) := by convert this; simp [ε]
  rw [this]
  have hε' : L' < (L+ε:ℝ) := by rw [hL', EReal.coe_lt_coe_iff]; linarith
  have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
  rw [eventually_atTop] at this; obtain ⟨N', hN⟩ := this
  set N := max N' (max m 1)
  have (n:ℤ) (hn: n ≥ N) : c (n+1) / c n ≤ (L + ε) := by
    have : n ≥ N' := by omega
    have npos : 0 < n := by omega
    specialize hN n this; norm_cast at hN; order
  set A := c N * (L+ε)^(-N)
  have hA : 0 < A := by specialize hpos N (by omega); positivity
  have why2 (n:ℤ) (hn: n ≥ N) : c n ≤ A * (L+ε)^n := by
    -- [Exercise solution]
    have hnat : ∀ k : ℕ, c (N + k) ≤ A * (L + ε) ^ (N + k) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [mul_assoc, ← zpow_add₀ (by positivity), neg_add_cancel, zpow_zero, mul_one]
      | succ k ih =>
        have hkN : N + k ≥ N := by omega
        have hck := hpos (N + k) (by omega)
        have hrat := this (N + k) hkN
        have hpow : (N : ℤ) + (k + 1 : ℕ) = (N + k : ℤ) + 1 := by omega
        rw [hpow]
        calc c ((N + k : ℤ) + 1)
            = (c ((N + k : ℤ) + 1) / c (N + k)) * c (N + k) := (div_mul_cancel₀ _ hck.ne').symm
          _ ≤ (L + ε) * (A * (L + ε) ^ (N + k : ℤ)) :=
            mul_le_mul hrat ih hck.le (by positivity)
          _ = A * (L + ε) ^ ((N + k : ℤ) + 1) := by
            rw [zpow_add_one₀ (by positivity)]; ring
    set k := (n - N).toNat
    have hn_eq : n = N + k := by omega
    rw [hn_eq]
    exact hnat k
  have why2_root (n:ℤ) (hn: n ≥ N) : (((c n)^(1/(n:ℝ)):ℝ):EReal) ≤ (A^(1/(n:ℝ)) * (L+ε):ℝ) := by
    rw [EReal.coe_le_coe_iff]
    have hn' : n > 0 := by omega
    calc
      _ ≤ (A * (L+ε)^n)^(1/(n:ℝ)) := by
        apply_rules [rpow_le_rpow, le_of_lt (hpos n _)]; omega; positivity
      _ = A^(1/(n:ℝ)) * ((L+ε)^n)^(1/(n:ℝ)) := mul_rpow (by positivity) (by positivity)
      _ = _ := by
        congr
        rw [←rpow_intCast, ←rpow_mul (by positivity)]
        convert rpow_one _
        field_simp
  calc
    _ ≤ atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)) * (L+ε):ℝ):EReal)) := by
      apply limsup_le_limsup <;> try isBoundedDefault
      rw [eventually_atTop]
      use N
    _ ≤ (atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)):ℝ):EReal))) * (atTop.limsup (fun n:ℤ ↦ ((L+ε:ℝ):EReal))) := by
      convert EReal.limsup_mul_le _ _ _ _ with n
      . rfl
      . apply Frequently.of_forall; intros; positivity
      . apply Eventually.of_forall; simp; positivity
      . simp [-coe_add]
      simp [-coe_add]; grind
    _ = (L+ε:ℝ) := by
      simp; convert one_mul _
      apply Tendsto.limsup_eq
      have h1 : Tendsto (fun n:ℤ ↦ (n:ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
      have h2 : Tendsto (fun n:ℤ ↦ A ^ (n:ℝ)⁻¹) atTop (nhds 1) := by
        have := ((continuous_const_rpow (a := A) (by positivity)).tendsto 0).comp h1
        simpa [Function.comp_def] using this
      have h3 : Tendsto (fun n:ℤ ↦ ((A ^ (n:ℝ)⁻¹ : ℝ) : EReal)) atTop (nhds ((1:ℝ):EReal)) :=
        (continuous_coe_real_ereal.tendsto 1).comp h2
      simpa using h3

/-- Corollary 7.5.3 (Ratio test, convergence). -/
theorem Series.ratio_test_pos {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.limsup (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) < 1) : s.absConverges := by
    apply Series.root_test_pos (lt_of_le_of_lt _ h)
    convert (ratio_ineq s.m _).2.2
    convert hnon using 1 with n
    simp

/-- Corollary 7.5.3 (Ratio test, divergence). -/
theorem Series.ratio_test_neg {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.liminf (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) > 1) : s.diverges := by
    apply Series.root_test_neg (lt_of_lt_of_le h _)
    convert (ratio_ineq s.m _).1.trans (ratio_ineq s.m _).2.1 with n; rfl
    all_goals convert hnon using 1 with n; simp

/-- Corollary 7.5.3(i) (Ratio test inconclusive, diverges) / Exercise 7.5.3 -/
theorem Series.ratio_test_inconclusive: ∃ s:Series, (∀ n ≥ s.m, s.seq n ≠ 0) ∧
  atTop.Tendsto (fun n ↦ |s.seq (n+1)| / |s.seq n|) (nhds 1) ∧ s.diverges := by
  -- [Exercise solution]
  refine ⟨((fun _ : ℕ ↦ (1 : ℝ)) : Series), ?_, ?_, Series.example_7_2_7⟩
  · intro n hn
    simp [hn]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
    have hn1 : n + 1 ≥ 0 := by omega
    simp [hn, hn1]

/-- Corollary 7.5.3(ii) (Ratio test inconclusive, absConverges) / Exercise 7.5.3 -/
theorem Series.ratio_test_inconclusive' : ∃ s:Series, (∀ n ≥ s.m, s.seq n ≠ 0) ∧
  atTop.Tendsto (fun n ↦ |s.seq (n+1)| / |s.seq n|) (nhds 1) ∧ s.absConverges := by
  -- [Exercise solution]
  set s : Series := Series.mk' (m := 1) (fun n ↦ 1 / (n : ℝ) ^ (2 : ℝ))
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n hn
    dsimp [s] at hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp [s, hn]
    positivity
  · have h1 : Tendsto (fun n : ℤ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
    have h2 : Tendsto (fun n : ℤ ↦ ((1 + (n : ℝ)⁻¹)⁻¹) ^ 2) atTop (nhds (((1 + (0 : ℝ))⁻¹) ^ 2)) :=
      ((tendsto_const_nhds.add h1).inv₀ (by norm_num)).pow 2
    have h2' : Tendsto (fun n : ℤ ↦ ((1 + (n : ℝ)⁻¹)⁻¹) ^ 2) atTop (nhds 1) := by
      simpa using h2
    refine h2'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℤ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℤ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hn1 : n + 1 ≥ 1 := by omega
    simp only [s, hn, hn1, ↓reduceDIte]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    norm_num [Real.rpow_two]
    field_simp
  · have hs_abs : s.abs = s := by
      ext n
      · rfl
      · by_cases hn : 1 ≤ n
        · simp [s, hn]
        · simp [s, hn]
    rw [Series.absConverges, hs_abs]
    exact (Series.converges_qseries 2 (by norm_num)).mpr (by norm_num)

/-- Proposition 7.5.4 -/
theorem Series.root_self_converges : atTop.Tendsto (fun (n:ℕ) ↦ (n:ℝ)^(1 / (n:ℝ))) (nhds 1) := by
  -- [Exercise solution]
  have hpos : ∀ n : ℤ, n ≥ 1 → (n : ℝ) > 0 := fun n hn ↦ by positivity
  have hineq := Series.ratio_ineq (c := fun n : ℤ ↦ (n : ℝ)) 1 hpos
  have hratio_tendsto : atTop.Tendsto (fun n : ℤ ↦ (((((n + 1 : ℤ) : ℝ) / (n : ℝ)) : ℝ) : EReal)) (nhds ((1 : ℝ) : EReal)) := by
    have h1 : Tendsto (fun n : ℤ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
    have h2 : Tendsto (fun n : ℤ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add h1
    have h3 : Tendsto (fun n : ℤ ↦ ((n + 1 : ℤ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      refine (by simpa using h2 : Tendsto (fun n : ℤ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds 1)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℤ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    exact (continuous_coe_real_ereal.tendsto 1).comp h3
  have hliminf : atTop.liminf (fun n : ℤ ↦ (((((n + 1 : ℤ) : ℝ) / (n : ℝ)) : ℝ) : EReal)) = 1 :=
    hratio_tendsto.liminf_eq
  have hlimsup : atTop.limsup (fun n : ℤ ↦ (((((n + 1 : ℤ) : ℝ) / (n : ℝ)) : ℝ) : EReal)) = 1 :=
    hratio_tendsto.limsup_eq
  have hle1 : 1 ≤ atTop.liminf (fun n : ℤ ↦ (((n : ℝ) ^ (1 / (n : ℝ)) : ℝ) : EReal)) := by
    rw [← hliminf]
    convert hineq.1
  have hle2 : atTop.limsup (fun n : ℤ ↦ (((n : ℝ) ^ (1 / (n : ℝ)) : ℝ) : EReal)) ≤ 1 := by
    rw [← hlimsup]
    convert hineq.2.2
  have htend_ereal : atTop.Tendsto (fun n : ℤ ↦ (((n : ℝ) ^ (1 / (n : ℝ)) : ℝ) : EReal)) (nhds ((1 : ℝ) : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le hle1 hle2 (by isBoundedDefault) (by isBoundedDefault)
  have htend_real : atTop.Tendsto (fun n : ℤ ↦ (n : ℝ) ^ (1 / (n : ℝ))) (nhds 1) :=
    EReal.tendsto_coe.mp htend_ereal
  exact htend_real.comp tendsto_natCast_atTop_atTop

/-- Exercise 7.5.2 -/
theorem Series.poly_mul_geom_converges {x:ℝ} (hx: |x|<1) (q:ℝ) : (fun n:ℕ ↦ (n:ℝ)^q * x^n : Series).converges
  ∧ atTop.Tendsto (fun n:ℕ ↦ (n:ℝ)^q * x^n) (nhds 0) := by
  -- [Exercise solution]
  set s : Series := (fun n:ℕ ↦ (n:ℝ)^q * x^n : Series)
  have hconv : s.converges := by
    apply Series.converges_of_absConverges
    apply Series.root_test_pos
    have htoNat : atTop.Tendsto (fun n : ℤ ↦ n.toNat) atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hroot : atTop.Tendsto (fun n : ℤ ↦ (n.toNat : ℝ) ^ (1 / (n.toNat : ℝ))) (nhds 1) :=
      Series.root_self_converges.comp htoNat
    have hpow : atTop.Tendsto (fun n : ℤ ↦ ((n.toNat : ℝ) ^ (1 / (n.toNat : ℝ))) ^ q * |x|) (nhds (1 ^ q * |x|)) :=
      ((continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp hroot).mul_const |x|
    rw [Real.one_rpow, one_mul] at hpow
    have htend_real : atTop.Tendsto (fun n : ℤ ↦ |s.seq n| ^ (1 / (n : ℝ))) (nhds |x|) := by
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℤ)] with n hn
      have hn0 : 0 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hcast : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
      have hseq : s.seq n = (n : ℝ) ^ q * x ^ n.toNat := by
        simp [s, hn0, hcast]
      symm
      calc |s.seq n| ^ (1 / (n : ℝ))
          = |(n : ℝ) ^ q * x ^ n.toNat| ^ (1 / (n : ℝ)) := by rw [hseq]
        _ = (|(n : ℝ) ^ q| * |x ^ n.toNat|) ^ (1 / (n : ℝ)) := by rw [_root_.abs_mul]
        _ = ((n : ℝ) ^ q * |x| ^ n.toNat) ^ (1 / (n : ℝ)) := by
            rw [abs_of_pos (rpow_pos_of_pos hn_pos q), abs_pow]
        _ = ((n : ℝ) ^ q) ^ (1 / (n : ℝ)) * (|x| ^ n.toNat) ^ (1 / (n : ℝ)) :=
            mul_rpow (by positivity) (by positivity)
        _ = ((n : ℝ) ^ (1 / (n : ℝ))) ^ q * |x| := by
            congr 1
            · rw [← rpow_mul hn_pos.le, mul_comm q, rpow_mul hn_pos.le]
            · rw [← rpow_natCast |x|, ← rpow_mul (abs_nonneg x), hcast]
              have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
              rw [hmul, rpow_one]
        _ = ((n.toNat : ℝ) ^ (1 / (n.toNat : ℝ))) ^ q * |x| := by rw [hcast]
    have htend_ereal : atTop.Tendsto (fun n : ℤ ↦ ((|s.seq n| ^ (1 / (n : ℝ)) : ℝ) : EReal)) (nhds ((|x| : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto |x|).comp htend_real
    rw [htend_ereal.limsup_eq, show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]
    exact hx
  refine ⟨hconv, ?_⟩
  have hdecay := (Series.decay_of_converges hconv).comp tendsto_natCast_atTop_atTop
  simpa [s, Function.comp_def] using hdecay

end Chapter7
