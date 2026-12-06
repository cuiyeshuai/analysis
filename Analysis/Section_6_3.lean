import Mathlib.Tactic
import Analysis.Section_6_1
import Analysis.Section_6_2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analysis I, Section 6.3: Suprema and infima of sequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Suprema and infima of sequences.

-/

namespace Chapter6

/-- Definition 6.3.1 (supremum of a sequence) -/
noncomputable abbrev Sequence.sup (a:Sequence) : EReal := sSup { x | ∃ n ≥ a.m, x = a n }

/-- Definition 6.3.1 (infimum of a sequence) -/
noncomputable abbrev Sequence.inf (a:Sequence) : EReal := sInf { x | ∃ n ≥ a.m, x = a n }

/-- Example 6.3.3 (a) -/
example : ((fun (n:ℕ) ↦ (-1:ℝ)^(n+1)):Sequence).sup = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨n, hn, rfl⟩
    have hn0 : 0 ≤ n := by simpa using hn
    lift n to ℕ using hn0
    rw [Sequence.eval_coe, ← EReal.coe_one, EReal.coe_le_coe_iff]
    exact (abs_le.mp (by simp : |(-1:ℝ)^(n+1)| ≤ 1)).2
  · apply le_sSup
    refine ⟨1, by simp, ?_⟩
    norm_num

/-- Example 6.3.3 (b) -/
example : ((fun (n:ℕ) ↦ (-1:ℝ)^(n+1)):Sequence).inf = -1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sInf_le
    refine ⟨0, by simp, ?_⟩
    norm_num
  · apply le_sInf
    rintro x ⟨n, hn, rfl⟩
    have hn0 : 0 ≤ n := by simpa using hn
    lift n to ℕ using hn0
    rw [Sequence.eval_coe, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    exact (abs_le.mp (by simp : |(-1:ℝ)^(n+1)| ≤ 1)).1

/-- Example 6.3.4 / Exercise 6.3.1 (a) -/
example : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).sup = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨n, hn, rfl⟩
    have hn0 : 0 ≤ n := by simpa using hn
    lift n to ℕ using hn0
    rw [Sequence.eval_coe, ← EReal.coe_one, EReal.coe_le_coe_iff, div_le_one (by positivity)]
    linarith
  · apply le_sSup
    refine ⟨0, by simp, ?_⟩
    norm_num

/-- Example 6.3.4 / Exercise 6.3.1 (b) -/
example : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).inf = 0 := by
  -- [Exercise solution]
  apply le_antisymm
  · by_contra! h
    have hle : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).inf ≤ (1:EReal) := by
      apply sInf_le
      refine ⟨0, by simp, ?_⟩
      norm_num
    obtain ⟨y, hy⟩ | htop | hbot := EReal.def ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).inf
    · rw [← hy] at h hle
      have hy_pos : 0 < y := by exact_mod_cast h
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy_pos
      have hN_le : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).inf ≤ ((1 / ((N:ℝ) + 1) : ℝ) : EReal) := by
        apply sInf_le
        refine ⟨(N:ℤ), by simp, ?_⟩
        simp
      rw [← hy, EReal.coe_le_coe_iff] at hN_le
      linarith
    · rw [htop] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top 1))
    · rw [hbot] at h
      exact absurd h (not_lt_of_ge bot_le)
  · apply le_sInf
    rintro x ⟨n, hn, rfl⟩
    have hn0 : 0 ≤ n := by simpa using hn
    lift n to ℕ using hn0
    rw [Sequence.eval_coe]
    norm_cast
    positivity

/-- Example 6.3.5 (a) -/
example : ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).sup = ⊤ := by
  -- [Exercise solution]
  rw [Sequence.sup, sSup_eq_top]
  intro b hb
  obtain ⟨y, hy⟩ | htop | hbot := EReal.def b
  · obtain ⟨N, hN⟩ := exists_nat_gt y
    refine ⟨((N + 1 : ℝ) : EReal), ⟨(N:ℤ), by simp, ?_⟩, ?_⟩
    · simp
    · rw [← hy, EReal.coe_lt_coe_iff]
      linarith
  · exact absurd (htop ▸ hb) (lt_irrefl _)
  · refine ⟨(1:EReal), ⟨(0:ℤ), by simp, ?_⟩, ?_⟩
    · simp
    · rw [hbot]
      exact EReal.bot_lt_coe 1

/-- Example 6.3.5 (b) -/
example : ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).inf = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sInf_le
    refine ⟨0, by simp, ?_⟩
    norm_num
  · apply le_sInf
    rintro x ⟨n, hn, rfl⟩
    have hn0 : 0 ≤ n := by simpa using hn
    lift n to ℕ using hn0
    rw [Sequence.eval_coe]
    norm_cast
    linarith

abbrev Sequence.BddAboveBy (a:Sequence) (M:ℝ) : Prop := ∀ n ≥ a.m, a n ≤ M

abbrev Sequence.BddAbove (a:Sequence) : Prop := ∃ M, a.BddAboveBy M

abbrev Sequence.BddBelowBy (a:Sequence) (M:ℝ) : Prop := ∀ n ≥ a.m, a n ≥ M

abbrev Sequence.BddBelow (a:Sequence) : Prop := ∃ M, a.BddBelowBy M

theorem Sequence.bounded_iff (a:Sequence) : a.IsBounded ↔ a.BddAbove ∧ a.BddBelow := by
  -- [Exercise solution]
  constructor
  · rintro ⟨M, _, hM⟩
    constructor
    · refine ⟨M, fun n _ ↦ (abs_le.mp (hM n)).2⟩
    · refine ⟨-M, fun n _ ↦ (abs_le.mp (hM n)).1⟩
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    refine ⟨max (max M₁ (-M₂)) 0, le_max_right _ _, fun n ↦ ?_⟩
    by_cases hn : n ≥ a.m
    · rw [abs_le]
      constructor
      · have h1 := hM₂ n hn
        linarith [le_max_right M₁ (-M₂), le_max_left (max M₁ (-M₂)) 0]
      · have h2 := hM₁ n hn
        linarith [le_max_left M₁ (-M₂), le_max_left (max M₁ (-M₂)) 0]
    · have hlt : n < a.m := lt_of_not_ge hn
      rw [a.vanish n hlt, abs_zero]
      exact le_max_right _ _

theorem Sequence.sup_of_bounded {a:Sequence} (h: a.IsBounded) : a.sup.IsFinite := by
  -- [Exercise solution]
  rw [Sequence.bounded_iff] at h
  obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := h
  have hle : a.sup ≤ (M₁ : EReal) := by
    apply sSup_le
    rintro x ⟨n, hn, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hM₁ n hn)
  have hge : (M₂ : EReal) ≤ a.sup := by
    calc (M₂ : EReal) ≤ (a a.m : EReal) := EReal.coe_le_coe_iff.mpr (hM₂ a.m (le_refl _))
      _ ≤ a.sup := le_sSup ⟨a.m, le_refl _, rfl⟩
  obtain ⟨y, hy⟩ | htop | hbot := EReal.def a.sup
  · exact ⟨y, hy⟩
  · rw [htop] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top M₁))
  · rw [hbot] at hge
    exact absurd hge (not_le_of_gt (EReal.bot_lt_coe M₂))

theorem Sequence.inf_of_bounded {a:Sequence} (h: a.IsBounded) : a.inf.IsFinite := by
  -- [Exercise solution]
  rw [Sequence.bounded_iff] at h
  obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := h
  have hge : (M₂ : EReal) ≤ a.inf := by
    apply le_sInf
    rintro x ⟨n, hn, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hM₂ n hn)
  have hle : a.inf ≤ (M₁ : EReal) := by
    calc a.inf ≤ (a a.m : EReal) := sInf_le ⟨a.m, le_refl _, rfl⟩
      _ ≤ (M₁ : EReal) := EReal.coe_le_coe_iff.mpr (hM₁ a.m (le_refl _))
  obtain ⟨y, hy⟩ | htop | hbot := EReal.def a.inf
  · exact ⟨y, hy⟩
  · rw [htop] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top M₁))
  · rw [hbot] at hge
    exact absurd hge (not_le_of_gt (EReal.bot_lt_coe M₂))

/-- Proposition 6.3.6 (a) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.le_sup {a:Sequence} {n:ℤ} (hn: n ≥ a.m) : a n ≤ a.sup := by
  -- [Exercise solution]
  apply le_sSup
  exact ⟨n, hn, rfl⟩

/-- Proposition 6.3.6 (b) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.sup_le_upper {a:Sequence} {M:EReal} (h: ∀ n ≥ a.m, a n ≤ M) : a.sup ≤ M := by
  -- [Exercise solution]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  exact h n hn

/-- Proposition 6.3.6 (c) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.exists_between_lt_sup {a:Sequence} {y:EReal} (h: y < a.sup ) :
    ∃ n ≥ a.m, y < a n ∧ a n ≤ a.sup := by
  -- [Exercise solution]
  by_contra! h'
  have hupper : ∀ n ≥ a.m, (a n : EReal) ≤ y := by
    intro n hn
    by_contra! hlt
    have hgt := h' n hn hlt
    exact absurd (le_sup hn) (not_le_of_gt hgt)
  exact absurd (sup_le_upper hupper) (not_le_of_gt h)

/-- Remark 6.3.7 (a) -/
theorem Sequence.ge_inf {a:Sequence} {n:ℤ} (hn: n ≥ a.m) : a n ≥ a.inf := by
  -- [Exercise solution]
  apply sInf_le
  exact ⟨n, hn, rfl⟩

/-- Remark 6.3.7 (b) -/
theorem Sequence.inf_ge_lower {a:Sequence} {M:EReal} (h: ∀ n ≥ a.m, a n ≥ M) : a.inf ≥ M := by
  -- [Exercise solution]
  apply le_sInf
  rintro x ⟨n, hn, rfl⟩
  exact h n hn

/-- Remark 6.3.7 (c) -/
theorem Sequence.exists_between_gt_inf {a:Sequence} {y:EReal} (h: y > a.inf ) :
    ∃ n ≥ a.m, y > a n ∧ a n ≥ a.inf := by
  -- [Exercise solution]
  by_contra! h'
  have hlower : ∀ n ≥ a.m, (a n : EReal) ≥ y := by
    intro n hn
    by_contra! hlt
    have hge := h' n hn hlt
    exact absurd (ge_inf hn) (not_le_of_gt hge)
  exact absurd (inf_ge_lower hlower) (not_le_of_gt h)

abbrev Sequence.IsMonotone (a:Sequence) : Prop := ∀ n ≥ a.m, a (n+1) ≥ a n

abbrev Sequence.IsAntitone (a:Sequence) : Prop := ∀ n ≥ a.m, a (n+1) ≤ a n

private lemma Sequence.monotone_le {a:Sequence} (hmono: a.IsMonotone) {n k:ℤ}
    (hn: a.m ≤ n) (hnk: n ≤ k) : a n ≤ a k := by
  -- [Exercise solution]
  have hd : ∀ d : ℕ, a n ≤ a (n + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc a n ≤ a (n + d) := ih
        _ ≤ a (n + d + 1) := hmono (n + d) (by omega)
        _ = a (n + ↑(d + 1)) := by push_cast; ring_nf
  have hdiff : 0 ≤ k - n := by omega
  obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le hdiff
  have hk : k = n + d := by omega
  rw [hk]
  exact hd d

private lemma Sequence.tendsTo_sup_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    ∃ S : ℝ, (S : EReal) = a.sup ∧ a.TendsTo S := by
  -- [Exercise solution]
  have hbelow : a.BddBelow := ⟨a a.m, fun n hn ↦ Sequence.monotone_le hmono (le_refl _) hn⟩
  have hbdd : a.IsBounded := (Sequence.bounded_iff a).mpr ⟨hbound, hbelow⟩
  obtain ⟨S, hS⟩ := Sequence.sup_of_bounded hbdd
  refine ⟨S, hS, ?_⟩
  rw [Sequence.tendsTo_iff]
  intro ε hε
  have hlt : ((S - ε : ℝ) : EReal) < a.sup := by
    rw [← hS, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨N, hNm, hN_gt, hN_le⟩ := Sequence.exists_between_lt_sup hlt
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_m : a.m ≤ n := by omega
  have h1 : S - ε < a n := by
    have hgt : ((S - ε : ℝ) : EReal) < (a n : EReal) := by
      calc ((S - ε : ℝ) : EReal) < (a N : EReal) := hN_gt
        _ ≤ (a n : EReal) := EReal.coe_le_coe_iff.mpr (Sequence.monotone_le hmono hNm hn)
    exact EReal.coe_lt_coe_iff.mp hgt
  have h2 : a n ≤ S := by
    have hle : (a n : EReal) ≤ (S : EReal) := by
      calc (a n : EReal) ≤ a.sup := Sequence.le_sup hn_m
        _ = (S : EReal) := hS.symm
    exact EReal.coe_le_coe_iff.mp hle
  rw [abs_le]
  constructor <;> linarith

/-- Proposition 6.3.8 (a) / Exercise 6.3.3 -/
theorem Sequence.convergent_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    a.Convergent := by
  -- [Exercise solution]
  obtain ⟨S, _, hTends⟩ := Sequence.tendsTo_sup_of_monotone hbound hmono
  exact ⟨S, hTends⟩

/-- Proposition 6.3.8 (b) / Exercise 6.3.3 -/
theorem Sequence.lim_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    lim a = a.sup := by
  -- [Exercise solution]
  obtain ⟨S, hS, hTends⟩ := Sequence.tendsTo_sup_of_monotone hbound hmono
  have hlim : lim a = S := (Sequence.lim_eq.mp hTends).2
  rw [hlim, hS]

theorem Sequence.convergent_of_antitone {a:Sequence} (hbound: a.BddBelow) (hmono: a.IsAntitone) :
    a.Convergent := by
  -- [Exercise solution]
  set b := (-1 : ℝ) • a
  have hb_m : b.m = a.m := rfl
  have hb_mono : b.IsMonotone := by
    intro n hn
    rw [hb_m] at hn
    simp only [b, Sequence.smul_eval]
    linarith [hmono n hn]
  have hb_bound : b.BddAbove := by
    obtain ⟨M, hM⟩ := hbound
    refine ⟨-M, fun n hn ↦ ?_⟩
    rw [hb_m] at hn
    simp only [b, Sequence.smul_eval]
    linarith [hM n hn]
  have hb_conv : b.Convergent := Sequence.convergent_of_monotone hb_bound hb_mono
  have ha_eq : a = (-1 : ℝ) • b := by
    ext n
    · rfl
    · simp [b]
  rw [ha_eq]
  exact (Sequence.lim_smul (-1) hb_conv).1

theorem Sequence.lim_of_antitone {a:Sequence} (hbound: a.BddBelow) (hmono: a.IsAntitone) :
    lim a = a.inf := by
  -- [Exercise solution]
  set b := (-1 : ℝ) • a
  have hb_m : b.m = a.m := rfl
  have hb_mono : b.IsMonotone := by
    intro n hn
    rw [hb_m] at hn
    simp only [b, Sequence.smul_eval]
    linarith [hmono n hn]
  have hb_bound : b.BddAbove := by
    obtain ⟨M, hM⟩ := hbound
    refine ⟨-M, fun n hn ↦ ?_⟩
    rw [hb_m] at hn
    simp only [b, Sequence.smul_eval]
    linarith [hM n hn]
  have hb_conv : b.Convergent := Sequence.convergent_of_monotone hb_bound hb_mono
  have ha_eq : a = (-1 : ℝ) • b := by
    ext n
    · rfl
    · simp [b]
  have hlim_a : lim a = - lim b := by
    conv_lhs => rw [ha_eq]
    rw [(Sequence.lim_smul (-1) hb_conv).2]
    ring
  have hlim_b : (lim b : EReal) = b.sup := Sequence.lim_of_monotone hb_bound hb_mono
  have hinf_eq : a.inf = - b.sup := by
    rw [Sequence.inf, EReal.inf_eq_neg_sup]
    congr 1
    simp only [Sequence.sup]
    congr 1
    ext x
    simp only [Set.mem_neg, Set.mem_ofPred_eq, b, hb_m, Sequence.smul_eval]
    constructor
    · rintro ⟨n, hn, hx⟩
      refine ⟨n, hn, ?_⟩
      have hxeq : x = -(a.seq n : EReal) := neg_eq_iff_eq_neg.mp hx
      rw [hxeq, neg_one_mul, EReal.coe_neg]
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n, hn, ?_⟩
      rw [neg_one_mul, EReal.coe_neg, neg_neg]
  rw [hlim_a, hinf_eq, EReal.coe_neg, hlim_b]

theorem Sequence.convergent_iff_bounded_of_monotone {a:Sequence} (ha: a.IsMonotone) :
    a.Convergent ↔ a.IsBounded := by
  -- [Exercise solution]
  constructor
  · exact Sequence.bounded_of_convergent
  · intro h
    rw [Sequence.bounded_iff] at h
    exact Sequence.convergent_of_monotone h.1 ha

theorem Sequence.bounded_iff_convergent_of_antitone {a:Sequence} (ha: a.IsAntitone) :
    a.Convergent ↔ a.IsBounded := by
  -- [Exercise solution]
  constructor
  · exact Sequence.bounded_of_convergent
  · intro h
    rw [Sequence.bounded_iff] at h
    exact Sequence.convergent_of_antitone h.2 ha

/-- Example 6.3.9 (a) -/
noncomputable abbrev Example_6_3_9 (n:ℕ) := ⌊ Real.pi * 10^n ⌋ / (10:ℝ)^n

private lemma Example_6_3_9_mono : (Example_6_3_9:Sequence).IsMonotone := by
  -- [Exercise solution]
  intro n hn
  have hn0 : 0 ≤ n := by simpa using hn
  lift n to ℕ using hn0
  have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, Sequence.eval_coe, Sequence.eval_coe]
  simp only [Example_6_3_9]
  show (⌊Real.pi * 10^n⌋ : ℝ) / (10:ℝ)^n ≤ (⌊Real.pi * 10^(n+1)⌋ : ℝ) / (10:ℝ)^(n+1)
  have hpow : (10:ℝ)^(n+1) = (10:ℝ)^n * 10 := pow_succ (10:ℝ) n
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfloor : (⌊Real.pi * 10^n⌋ : ℝ) * 10 ≤ (⌊Real.pi * 10^(n+1)⌋ : ℝ) := by
    have hZ : ⌊Real.pi * 10^n⌋ * 10 ≤ ⌊Real.pi * 10^(n+1)⌋ := by
      rw [Int.le_floor]
      push_cast
      calc (⌊Real.pi * 10^n⌋ : ℝ) * 10 ≤ (Real.pi * 10^n) * 10 := by
            gcongr
            exact Int.floor_le _
        _ = Real.pi * 10^(n+1) := by rw [pow_succ]; ring
    exact_mod_cast hZ
  calc (⌊Real.pi * 10^n⌋ : ℝ) * ((10:ℝ)^n * 10)
      = ((⌊Real.pi * 10^n⌋ : ℝ) * 10) * (10:ℝ)^n := by ring
    _ ≤ (⌊Real.pi * 10^(n+1)⌋ : ℝ) * (10:ℝ)^n := by gcongr

private lemma Example_6_3_9_bdd : (Example_6_3_9:Sequence).BddAboveBy 4 := by
  -- [Exercise solution]
  intro n hn
  have hn0 : 0 ≤ n := by simpa using hn
  lift n to ℕ using hn0
  rw [Sequence.eval_coe]
  simp only [Example_6_3_9]
  rw [div_le_iff₀ (by positivity)]
  calc (⌊Real.pi * 10^n⌋ : ℝ) ≤ Real.pi * 10^n := Int.floor_le _
    _ ≤ 4 * 10^n := by gcongr; exact Real.pi_le_four

/-- Example 6.3.9 (b) -/
example : (Example_6_3_9:Sequence).IsMonotone := by
  -- [Exercise solution]
  exact Example_6_3_9_mono

/-- Example 6.3.9 (c) -/
example : (Example_6_3_9:Sequence).BddAboveBy 4 := by
  -- [Exercise solution]
  exact Example_6_3_9_bdd

/-- Example 6.3.9 (d) -/
example : (Example_6_3_9:Sequence).Convergent := by
  -- [Exercise solution]
  exact Sequence.convergent_of_monotone ⟨4, Example_6_3_9_bdd⟩ Example_6_3_9_mono

/-- Example 6.3.9 (e) -/
example : lim (Example_6_3_9:Sequence) ≤ 4 := by
  -- [Exercise solution]
  have hlim := Sequence.lim_of_monotone ⟨4, Example_6_3_9_bdd⟩ Example_6_3_9_mono
  have hsup : (Example_6_3_9:Sequence).sup ≤ (4 : EReal) := by
    apply Sequence.sup_le_upper
    intro n hn
    exact EReal.coe_le_coe_iff.mpr (Example_6_3_9_bdd n hn)
  rw [← hlim] at hsup
  exact EReal.coe_le_coe_iff.mp hsup

/-- Proposition 6.3.1 -/
theorem lim_of_exp {x:ℝ} (hpos: 0 < x) (hbound: x < 1) :
    ((fun (n:ℕ) ↦ x^n):Sequence).Convergent ∧ lim ((fun (n:ℕ) ↦ x^n):Sequence) = 0 := by
  -- This proof is written to follow the structure of the original text.
  set a := ((fun (n:ℕ) ↦ x^n):Sequence)
  have why : a.IsAntitone := by
    -- [Exercise solution]
    intro n hn
    have hn0 : 0 ≤ n := by simpa [a] using hn
    lift n to ℕ using hn0
    have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]
    dsimp [a]
    split_ifs with h
    · rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hpos.le n) hbound.le
    · omega
  have hbound : a.BddBelowBy 0 := by intro n _; positivity
  have hbound' : a.BddBelow := by use 0
  have hconv := a.convergent_of_antitone hbound' why
  set L := lim a
  have : lim ((fun (n:ℕ) ↦ x^(n+1)):Sequence) = x * L := by
    rw [←(a.lim_smul x hconv).2]; congr; ext n; rfl
    simp [a, pow_succ', HSMul.hSMul, SMul.smul]
  have why2 : lim ((fun (n:ℕ) ↦ x^(n+1)):Sequence) = lim ((fun (n:ℕ) ↦ x^n):Sequence) := by
    -- [Exercise solution]
    have hshift : ((fun (n:ℕ) ↦ x^(n+1)):Sequence) =
        Sequence.mk' a.m (fun n : {n // n ≥ a.m} ↦ a (n+1)) := by
      ext n
      · rfl
      · have hm : a.m = 0 := rfl
        by_cases hn : n ≥ 0
        · lift n to ℕ using hn
          have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
          rw [Sequence.eval_coe, Sequence.eval_mk _ (by rw [hm]; omega)]
          dsimp [a]
          rw [h1]
          split_ifs with h
          · simp
          · omega
        · have hlt : n < 0 := lt_of_not_ge hn
          rw [Sequence.vanish _ n hlt, Sequence.vanish _ n (by rw [hm]; exact hlt)]
    have htends : ((fun (n:ℕ) ↦ x^(n+1)):Sequence).TendsTo (lim a) := by
      rw [hshift]
      exact (Sequence.tendsTo_of_shift 1).mp (Sequence.lim_def hconv)
    exact (Sequence.lim_eq.mp htends).2
  convert_to x * L = 1 * L at why2; simp [a,L]
  have hx : x ≠ 1 := by grind
  simp_all [-one_mul]

/-- Exercise 6.3.4 -/
theorem lim_of_exp' {x:ℝ} (hbound: x > 1) : ¬((fun (n:ℕ) ↦ x^n):Sequence).Convergent := by
  -- [Exercise solution]
  intro hconv
  obtain ⟨M, hM0, hM⟩ := Sequence.bounded_of_convergent hconv
  have hδ : 0 < x - 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (x - 1))
  have hbern : 1 + (N : ℝ) * (x - 1) ≤ x^N := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x - 1) N
    simpa [add_sub_cancel] using h
  have hle : x^N ≤ M := by
    have habs := hM N
    rw [Sequence.eval_coe] at habs
    exact (abs_le.mp habs).2
  have hgt : M < (N : ℝ) * (x - 1) := (div_lt_iff₀ hδ).mp hN
  linarith

end Chapter6
