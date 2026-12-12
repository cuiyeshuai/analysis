import Mathlib.Tactic
import Analysis.Section_7_3
/-!
# Analysis I, Section 7.4: Rearrangement of series

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Rearrangement of non-negative or absolutely convergent series.
-/

namespace Chapter7

theorem Series.sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0) : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind
      simp

/-- Proposition 7.4.1 -/
theorem Series.converges_of_permute_nonneg {a:ℕ → ℝ} (ha: (a:Series).nonneg) (hconv: (a:Series).converges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n) : Series).converges ∧ (a:Series).sum = (fun n ↦ a (f n) : Series).sum := by
  -- This proof is written to follow the structure of the original text.
  set af : ℕ → ℝ := fun n ↦ a (f n)
  have haf : (af:Series).nonneg := by
    intro n; by_cases h : n ≥ 0 <;> simp [h, af]
    specialize ha (f n.toNat); grind
  set S := (a:Series).partial
  set T := (af:Series).partial
  have hSmono : Monotone S := Series.partial_of_nonneg ha
  have hTmono : Monotone T := Series.partial_of_nonneg haf
  set L := iSup S
  set L' := iSup T
  have hSBound : ∃ Q, ∀ N, S N ≤ Q := (converges_of_nonneg_iff ha).mp hconv
  suffices : (∃ Q, ∀ M, T M ≤ Q) ∧ L = L'
  . have Ssum : L = (a:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L]
      apply tendsto_atTop_isLUB hSmono (isLUB_csSup _ _)
      . use (S 0); aesop
      obtain ⟨Q, hQ⟩ := hSBound; use Q; simp [upperBounds, hQ]
    have Tsum : L' = (af:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L']
      apply tendsto_atTop_isLUB hTmono (isLUB_csSup _ _)
      . use (T 0); aesop
      obtain ⟨Q, hQ⟩ := this.1; use Q; simp [upperBounds, hQ]
    simp [←Ssum, ←Tsum, this.2, converges_of_nonneg_iff haf]
    convert this.1
  have hTL (M:ℤ) : T M ≤ L := by
    by_cases hM : M ≥ 0
    swap
    . have hM' : M < 0 := by linarith
      simp [T, Series.partial, hM']
      convert le_ciSup (f := S) ?_ (-1)
      . simp [S, Series.partial]
      simp [BddAbove, Set.Nonempty, upperBounds, hSBound]
    set Y := Finset.Iic M.toNat
    have hN : ∃ N, ∀ m ∈ Y, f m ≤ N := by
      use (Y.image f).sup id; intro m hm
      apply Finset.le_sup (f := id); grind
    obtain ⟨N, hN⟩ := hN
    calc
      _ = ∑ m ∈ Y, af m := by simp [T, Series.partial, af]; exact sum_eq_sum af hM
      _ = ∑ n ∈ f '' Y, a n := by symm; convert Finset.sum_image (by solve_by_elim [hf.injective]); simp
      _ ≤ ∑ n ∈ .Iic N, a n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro _ _; aesop
        intro i _ _; specialize ha i; aesop
      _ = S N := by simp [S, Series.partial]; symm; apply sum_eq_sum (N:=N) a; positivity
      _ ≤ L := by apply le_ciSup _ (N:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hSBound]
  have hTbound : ∃ Q, ∀ M, T M ≤ Q := by use L
  simp [hTbound]
  have hSL' (N:ℤ) : S N ≤ L' := by
    by_cases hN : N ≥ 0
    swap
    . have hN' : N < 0 := by linarith
      simp [S, Series.partial, hN']
      convert le_ciSup (f := T) ?_ (-1)
      . simp [T, Series.partial]
      simp [BddAbove, Set.Nonempty, upperBounds, hTbound]
    set X := Finset.Iic N.toNat
    have hM : ∃ M, ∀ n ∈ X, ∃ m, f m = n ∧ m ≤ M := by
      use (X.preimage f (Set.injOn_of_injective hf.1)).sup id
      intro n hn; obtain ⟨m, hm⟩ := hf.2 n
      refine ⟨ _, hm, ?_ ⟩
      apply Finset.le_sup (f := id)
      simp [Finset.mem_preimage, hm, hn]
    obtain ⟨M, hM⟩ := hM
    have sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0)
      : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind
      simp
    calc
      _ = ∑ n ∈ X, a n := by simp [S, sum_eq_sum, hN, X]
      _ = ∑ n ∈ ((Finset.Iic M).filter (f · ∈ X)).image f, a n := by
        congr; ext; simp; constructor
        . intro h; obtain ⟨ m, rfl, hm' ⟩ := hM _ h; use m
        rintro ⟨ _, ⟨ _, _⟩, rfl ⟩; simp_all
      _ ≤ ∑ m ∈ .Iic M, af m := by
        rw [Finset.sum_image (by solve_by_elim [hf.injective])]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        . aesop
        intro i _ _; specialize haf i; aesop
      _ = T M := by simp [T, Series.partial, af]; symm; apply sum_eq_sum af; positivity
      _ ≤ L' := by apply le_ciSup _ (M:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hTbound]
  linarith [ciSup_le hSL', ciSup_le hTL]

/-- Example 7.4.2 -/
theorem Series.zeta_2_converges : (fun n:ℕ ↦ 1/(n+1:ℝ)^2 : Series).converges := by
  -- [Exercise solution]
  have hconv : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ (2:ℝ) : Series).converges := by
    rw [converges_qseries 2 (by norm_num)]
    norm_num
  have hshift := Series.shift (convergesTo_sum hconv) (-1)
  refine ⟨(mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ (2:ℝ) : Series).sum, ?_⟩
  convert hshift using 1
  ext n
  · norm_num
  · by_cases hn : n ≥ 0
    · have hn1 : n - (-1) ≥ 1 := by omega
      simp [hn]
      have hcast : ((n.toNat : ℝ) + 1) = ((n - (-1) : ℤ) : ℝ) := by
        norm_cast
        omega
      rw [hcast]
      norm_cast
    · simp [hn]

private lemma Series.permuted_zeta_2_aux :
    (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).converges ∧
    (fun n:ℕ ↦ 1/(n+1:ℝ)^2 : Series).sum =
      (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).sum := by
  let a : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ) ^ 2
  have ha : (a : Series).nonneg := by
    intro n
    by_cases hn : n ≥ 0 <;> simp [hn, a]
    positivity
  let f : ℕ → ℕ := fun n ↦ if Even n then n + 1 else n - 1
  have hf_inv : Function.Involutive f := by
    intro n
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hn
      simp [f, hn, hn1]
    · have hn_pos : n ≥ 1 := by
        rcases eq_or_ne n 0 with rfl | hne
        · exact absurd Even.zero hn
        · omega
      have hn1 : Even (n - 1) := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
        refine ⟨k, ?_⟩
        omega
      simp [f, hn, hn1]
      omega
  have hperm := Series.converges_of_permute_nonneg ha Series.zeta_2_converges hf_inv.bijective
  have hseq : ∀ n, a (f n) = if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 := by
    intro n
    by_cases hn : Even n
    · simp [a, f, hn]
      ring
    · have hn_pos : n ≥ 1 := by
        rcases eq_or_ne n 0 with rfl | hne
        · exact absurd Even.zero hn
        · omega
      simp [a, f, hn]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        norm_cast
        omega
      rw [hcast]
  have hseries : ((fun n ↦ a (f n)) : Series) =
      (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series) := by
    ext n
    · rfl
    · by_cases hn : 0 ≤ n <;> simp [hn, hseq]
  rw [hseries] at hperm
  exact hperm

theorem Series.permuted_zeta_2_converges :
  (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).converges := by
    -- [Exercise solution]
    exact Series.permuted_zeta_2_aux.1

theorem Series.permuted_zeta_2_eq_zeta_2 :
  (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).sum = (fun n:ℕ ↦ 1/(n+1:ℝ)^2 : Series).sum := by
    -- [Exercise solution]
    exact Series.permuted_zeta_2_aux.2.symm

/-- Proposition 7.4.3 (Rearrangement of series) -/
theorem Series.absConverges_of_permute {a:ℕ → ℝ} (ha : (a:Series).absConverges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n):Series).absConverges  ∧ (a:Series).sum = (fun n ↦ a (f n) : Series).sum := by
  -- This proof is written to follow the structure of the original text.
  set L := (a:Series).abs.sum
  have hconv := converges_of_absConverges ha
  unfold absConverges at ha
  have habs : (fun n ↦ |a (f n)| : Series).converges ∧ L = (fun n ↦ |a (f n)| : Series).sum := by
    convert converges_of_permute_nonneg (a := fun n ↦ |a n|) _ _ hf using 3
    . simp; ext n; by_cases n ≥ 0 <;> grind
    . intro n; by_cases h: n ≥ 0 <;> simp [h]
    convert ha with n; by_cases n ≥ 0 <;> grind
  set L' := (a:Series).sum
  set af : ℕ → ℝ := fun n ↦ a (f n)
  suffices : (af:Series).convergesTo L'
  . simp [sum_of_converges this, absConverges]
    convert habs.1 with n; by_cases n ≥ 0 <;> grind
  simp [convergesTo, LinearOrderedAddCommGroup.tendsto_nhds]
  intro ε hε
  rw [converges_iff_tail_decay] at ha
  obtain ⟨N₁, hN₁, ha⟩ := ha _ (half_pos hε); simp at hN₁
  have : ∃ N ≥ N₁, |(a:Series).partial N - L'| < ε/2 := by
    apply convergesTo_sum at hconv
    simp [convergesTo, LinearOrderedAddCommGroup.tendsto_nhds] at hconv
    obtain ⟨N, hN⟩ := hconv _ (half_pos hε)
    use max N N₁, (by grind); apply hN; grind
  obtain ⟨N, hN, hN2⟩ := this
  have hNpos : N ≥ 0 := by linarith
  let finv : ℕ → ℕ := Function.invFun f
  have : ∃ M, ∀ n ≤ N.toNat, finv n ≤ M := by
    use ((Finset.Iic (N.toNat)).image finv).sup id
    intro n hn
    apply Finset.le_sup (f := id); simp [Finset.mem_image]; use n, hn; rfl
  obtain ⟨M, hM⟩ := this; use M; intro M' hM'
  have hM'_pos : M' ≥ 0 := by linarith
  have why : (Finset.Iic M'.toNat).image f ⊇ .Iic N.toNat := by
    -- [Exercise solution]
    intro n hn
    simp only [Finset.mem_Iic] at hn
    simp only [Finset.mem_image, Finset.mem_Iic]
    refine ⟨finv n, ?_, Function.invFun_eq (hf.2 n)⟩
    have := hM n hn
    omega
  set X : Finset ℕ := (Finset.Iic M'.toNat).image f \ .Iic N.toNat
  have claim : ∑ m ∈ .Iic M'.toNat, a (f m) = ∑ n ∈ .Iic N.toNat, a n + ∑ n ∈ X, a n := calc
    _ = ∑ n ∈ (Finset.Iic M'.toNat).image f , a n := by
      symm; apply Finset.sum_image; solve_by_elim [hf.1]
    _ = _ := by
      convert Finset.sum_union _ using 2
      . simp [X, why]
      . infer_instance
      rw [Finset.disjoint_right]; intro n hn; simp only [X, Finset.mem_sdiff] at hn; tauto
  obtain ⟨q', hq⟩ := X.bddAbove
  set q := max q' N.toNat
  have why2 : X ⊆ Finset.Icc (N.toNat+1) q := by
    -- [Exercise solution]
    intro x hx
    simp only [Finset.mem_Icc]
    have hx_not : x ∉ Finset.Iic N.toNat := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_Iic] at hx_not
    have hx_le : x ≤ q := le_trans (hq hx) (le_max_left _ _)
    omega
  have claim2 : |∑ n ∈ X, a n| ≤ ε/2 := calc
    _ ≤ ∑ n ∈ X, |a n| := X.abs_sum_le_sum_abs a
    _ ≤ ∑ n ∈ .Icc (N.toNat+1) q, |a n| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg why2; simp
    _ ≤ ε/2 := by
      convert ha (N.toNat+1) _ q _ <;> try omega
      simp [hNpos]; rw [abs_of_nonneg (by positivity)]; symm
      convert Finset.sum_image (g := fun (n:ℕ) ↦ (n:ℤ)) (by simp) using 2
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind
      simp
  calc
    _ ≤ |(af:Series).partial M' - (a:Series).partial N| + |(a:Series).partial N - L'| := abs_sub_le _ _ _
    _ < |(af:Series).partial M' - (a:Series).partial N| + ε/2 := by gcongr
    _ ≤ ε/2 + ε/2 := by
      gcongr; convert claim2
      simp [Series.partial, sum_eq_sum _ hM'_pos, sum_eq_sum _ hNpos]; grind
    _ = ε := by ring


/-- Example 7.4.4 -/
noncomputable abbrev Series.a_7_4_4 : ℕ → ℝ := fun n ↦ (-1:ℝ)^n / (n+2)

theorem Series.ex_7_4_4_conv : (a_7_4_4 : Series).converges := by
  -- [Exercise solution]
  let b : { n : ℤ // n ≥ 0 } → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hb_nonneg : ∀ n, b n ≥ 0 := fun n ↦ by
    have : (0 : ℤ) ≤ n := n.property
    dsimp [b]
    positivity
  have hb_anti : Antitone b := by
    intro x y hxy
    dsimp [b]
    have hx : (0 : ℝ) < (x : ℝ) + 2 := by
      have : (0 : ℤ) ≤ x := x.property
      positivity
    apply one_div_le_one_div_of_le hx
    have : (x : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr hxy
    linarith
  have hlim : Filter.atTop.Tendsto b (nhds 0) := by
    have : Nonempty { n : ℤ // n ≥ 0 } := ⟨⟨0, le_rfl⟩⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨⟨N, by positivity⟩, ?_⟩
    intro n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ N by positivity]
    have hb_nonneg_n : 0 ≤ b n := hb_nonneg n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb_nonneg_n]
    dsimp [b]
    rw [div_lt_iff₀ hpos]
    have hN' : 1 < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN]
    nlinarith
  have hconv := (Series.converges_of_alternating hb_nonneg hb_anti).mpr hlim
  convert hconv using 1
  ext n
  · rfl
  · by_cases hn : 0 ≤ n
    · simp [hn, a_7_4_4, b]
      have hcast : (n.toNat : ℝ) = (n : ℝ) := by
        norm_cast
        omega
      rw [hcast]
      have hzpow : (-1 : ℝ) ^ n.toNat = (-1 : ℝ) ^ n := by
        rw [← zpow_natCast]
        congr 1
        omega
      rw [hzpow]
      ring
    · simp [hn]

theorem Series.ex_7_4_4_sum : (a_7_4_4 : Series).sum > 0 := by
  -- [Exercise solution]
  set S := (a_7_4_4 : Series).partial
  have hpartial_succ : ∀ (k : ℤ), k ≥ -1 →
      S (k + 1) = S k + (a_7_4_4 : Series).seq (k + 1) := by
    intro k hk
    exact Series.partial_succ (a_7_4_4 : Series) hk
  have h_odd : ∀ k : ℕ, (1 / 6 : ℝ) ≤ S (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      have hm1 : S (-1) = 0 := Series.partial_of_lt (by simp)
      have h0 := hpartial_succ (-1) (by omega)
      rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h0
      have h1 := hpartial_succ 0 (by omega)
      rw [show (0 : ℤ) + 1 = 1 by norm_num] at h1
      have hs0 : (a_7_4_4 : Series).seq 0 = 1 / 2 := by simp [a_7_4_4]
      have hs1 : (a_7_4_4 : Series).seq 1 = -1 / 3 := by simp [a_7_4_4]; norm_num
      rw [show 2 * ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, h1, h0, hm1, hs0, hs1]
      norm_num
    | succ k hk =>
      have h1 := hpartial_succ (2 * k + 1) (by omega)
      rw [show (2 * (k : ℤ) + 1) + 1 = 2 * k + 2 by omega] at h1
      have h2 := hpartial_succ (2 * k + 2) (by omega)
      rw [show (2 * (k : ℤ) + 2) + 1 = 2 * ↑(k + 1) + 1 by omega] at h2
      have hs2 : (a_7_4_4 : Series).seq (2 * k + 2) = a_7_4_4 (2 * k + 2) := by
        rw [show (2 * (k : ℤ) + 2) = ↑(2 * k + 2) by omega]
        exact Series.eval_coe a_7_4_4 (2 * k + 2)
      have hs3 : (a_7_4_4 : Series).seq (2 * ↑(k + 1) + 1) = a_7_4_4 (2 * k + 3) := by
        rw [show (2 * ↑(k + 1) + 1 : ℤ) = ↑(2 * k + 3) by omega]
        exact Series.eval_coe a_7_4_4 (2 * k + 3)
      have hpair : a_7_4_4 (2 * k + 2) + a_7_4_4 (2 * k + 3) ≥ 0 := by
        simp only [a_7_4_4]
        have heven : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
        have hodd : (-1 : ℝ) ^ (2 * k + 3) = -1 := Odd.neg_one_pow ⟨k + 1, by omega⟩
        rw [heven, hodd, neg_div]
        have hle : (1 : ℝ) / (↑(2 * k + 3) + 2) ≤ 1 / (↑(2 * k + 2) + 2) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast; linarith
        linarith
      rw [h2, h1, hs2, hs3]
      linarith
  have h_ge : ∀ N : ℤ, N ≥ 1 → (1 / 6 : ℝ) ≤ S N := by
    intro N hN
    rcases Nat.even_or_odd N.toNat with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_pos : k ≥ 1 := by omega
      have hN_eq : N = (2 * ↑(k - 1) + 1 : ℤ) + 1 := by omega
      rw [hN_eq, hpartial_succ _ (by omega)]
      have hseq_nonneg : 0 ≤ (a_7_4_4 : Series).seq ((2 * ↑(k - 1) + 1 : ℤ) + 1) := by
        rw [show (2 * ↑(k - 1) + 1 : ℤ) + 1 = ↑(2 * (k - 1) + 2) by omega]
        rw [Series.eval_coe a_7_4_4 (2 * (k - 1) + 2)]
        simp only [a_7_4_4]
        have heven : (-1 : ℝ) ^ (2 * (k - 1) + 2) = 1 := Even.neg_one_pow ⟨k, by omega⟩
        rw [heven]
        positivity
      have h1 := h_odd (k - 1)
      linarith
    · have hN_eq : N = 2 * k + 1 := by omega
      rw [hN_eq]
      exact h_odd k
  have hsum : (1 / 6 : ℝ) ≤ (a_7_4_4 : Series).sum := by
    apply ge_of_tendsto (Series.convergesTo_sum Series.ex_7_4_4_conv)
    rw [Filter.eventually_atTop]
    exact ⟨1, h_ge⟩
  linarith

abbrev Series.f_7_4_4 : ℕ → ℕ := fun n ↦ if n % 3 = 0 then 2 * (n/3) else 4 * (n/3) + 2 * (n % 3) - 1

theorem Series.f_7_4_4_bij : Function.Bijective f_7_4_4 := by
  -- [Exercise solution]
  let g : ℕ → ℕ := fun m ↦
    if m % 2 = 0 then 3 * (m / 2)
    else if m % 4 = 1 then 3 * (m / 4) + 1
    else 3 * (m / 4) + 2
  rw [Function.bijective_iff_has_inverse]
  refine ⟨g, ?_, ?_⟩
  · intro n
    dsimp [f_7_4_4, g]
    split_ifs <;> omega
  · intro m
    dsimp [f_7_4_4, g]
    split_ifs <;> omega

private lemma Series.ex_7_4_4'_aux :
    ∃ L < 0, (fun n ↦ a_7_4_4 (f_7_4_4 n) : Series).convergesTo L := by
  let b : ℕ → ℝ := fun n ↦ a_7_4_4 (f_7_4_4 n)
  let c : ℕ → ℝ := fun k ↦ 1 / ((2 * k + 2 : ℝ) * (4 * k + 3) * (4 * k + 5))
  have hb_block : ∀ k : ℕ, b (3 * k) + b (3 * k + 1) + b (3 * k + 2) = - c k := by
    intro k
    have h0 : f_7_4_4 (3 * k) = 2 * k := by dsimp [f_7_4_4]; split_ifs <;> omega
    have h1 : f_7_4_4 (3 * k + 1) = 4 * k + 1 := by dsimp [f_7_4_4]; split_ifs <;> omega
    have h2 : f_7_4_4 (3 * k + 2) = 4 * k + 3 := by dsimp [f_7_4_4]; split_ifs <;> omega
    have he0 : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by omega⟩
    have ho1 : (-1 : ℝ) ^ (4 * k + 1) = -1 := Odd.neg_one_pow ⟨2 * k, by omega⟩
    have ho2 : (-1 : ℝ) ^ (4 * k + 3) = -1 := Odd.neg_one_pow ⟨2 * k + 1, by omega⟩
    dsimp [b, c, a_7_4_4]
    rw [h0, h1, h2, he0, ho1, ho2]
    push_cast
    field_simp
    ring
  have hc_nonneg : (c : Series).nonneg := by
    intro n
    by_cases hn : n ≥ 0 <;> simp [hn, c]
    positivity
  have hc_conv : (c : Series).converges := by
    have hz_nonneg : (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2 : Series).nonneg := by
      intro n
      by_cases hn : n ≥ 0 <;> simp [hn]
      positivity
    rw [Series.converges_of_nonneg_iff hc_nonneg]
    obtain ⟨Q, hQ⟩ := (Series.converges_of_nonneg_iff hz_nonneg).mp Series.zeta_2_converges
    use Q
    intro N
    by_cases hN : N ≥ 0
    swap
    · have hN' : N < 0 := by omega
      rw [Series.partial_of_lt (by simp; exact hN')]
      have hQ0 := hQ (-1)
      rw [Series.partial_of_lt (by simp)] at hQ0
      exact hQ0
    calc
      (c : Series).partial N
        = ∑ k ∈ Finset.Iic N.toNat, c k := by
          simp only [Series.partial]
          exact Series.sum_eq_sum c hN
      _ ≤ ∑ k ∈ Finset.Iic N.toNat, 1 / (k + 1 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          dsimp [c]
          have hden : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
          apply one_div_le_one_div_of_le hden
          have hk : (0 : ℝ) ≤ k := by positivity
          nlinarith
      _ = (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2 : Series).partial N := by
          simp only [Series.partial]
          exact (Series.sum_eq_sum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) hN).symm
      _ ≤ Q := hQ N
  have hc_sum_pos : 0 < (c : Series).sum := by
    have h0 : (c : Series).partial 0 = 1 / 30 := by
      have hm1 : (c : Series).partial (-1) = 0 := Series.partial_of_lt (by simp)
      have hs := Series.partial_succ (c : Series) (N := -1) (by simp)
      rw [hm1, zero_add, show (-1 : ℤ) + 1 = ↑(0 : ℕ) by rfl, Series.eval_coe c 0] at hs
      dsimp [c] at hs
      linarith
    have hle := Series.partial_le_sum_of_nonneg hc_nonneg hc_conv 0
    linarith
  let neg_c : ℕ → ℝ := fun k ↦ - c k
  have hneg_c_series : (neg_c : Series) = (-1 : ℝ) • (c : Series) := by
    rw [Series.smul_coe]
    ext n
    · rfl
    · by_cases hn : 0 ≤ n <;> simp [hn, neg_c]
  have hneg_c_smul := Series.smul (c := (-1 : ℝ)) hc_conv
  rw [← hneg_c_series] at hneg_c_smul
  obtain ⟨hneg_c_conv, hneg_c_sum⟩ := hneg_c_smul
  set Sb := (b : Series).partial
  set Snc := (neg_c : Series).partial
  have hSb_succ : ∀ n : ℕ, Sb n = Sb ((n : ℤ) - 1) + b n := by
    intro n
    have h := Series.partial_succ (b : Series) (N := (n : ℤ) - 1) (by simp; omega)
    change Sb (((n : ℤ) - 1) + 1) = Sb ((n : ℤ) - 1) + (b : Series).seq (((n : ℤ) - 1) + 1) at h
    rw [show ((n : ℤ) - 1) + 1 = ↑n by omega, Series.eval_coe b n] at h
    exact h
  have hSnc_succ : ∀ n : ℕ, Snc n = Snc ((n : ℤ) - 1) + neg_c n := by
    intro n
    have h := Series.partial_succ (neg_c : Series) (N := (n : ℤ) - 1) (by simp; omega)
    change Snc (((n : ℤ) - 1) + 1) = Snc ((n : ℤ) - 1) + (neg_c : Series).seq (((n : ℤ) - 1) + 1) at h
    rw [show ((n : ℤ) - 1) + 1 = ↑n by omega, Series.eval_coe neg_c n] at h
    exact h
  have hpartial_block : ∀ k : ℕ, Sb (3 * k + 2) = Snc k := by
    intro k
    induction k with
    | zero =>
      have hm1 : Sb (-1) = 0 := Series.partial_of_lt (by simp)
      have hb0 : Sb 0 = b 0 := by
        have h := hSb_succ 0
        rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, hm1, zero_add] at h
        simpa using h
      have hb1 : Sb 1 = b 0 + b 1 := by
        have h := hSb_succ 1
        rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, hb0] at h
        simpa using h
      have hb2 : Sb 2 = b 0 + b 1 + b 2 := by
        have h := hSb_succ 2
        rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, hb1] at h
        simpa using h
      have hnc0 : Snc 0 = neg_c 0 := by
        have hm1' : Snc (-1) = 0 := Series.partial_of_lt (by simp)
        have h := hSnc_succ 0
        rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, hm1', zero_add] at h
        simpa using h
      have hblk := hb_block 0
      simp only [Nat.mul_zero, Nat.zero_add] at hblk
      rw [show (3 * ((0 : ℕ) : ℤ) + 2 : ℤ) = 2 by rfl, show ((0 : ℕ) : ℤ) = 0 by rfl, hb2, hnc0, hblk]
    | succ k hk =>
      have hb3 : Sb (3 * k + 3) = Sb (3 * k + 2) + b (3 * k + 3) := by
        have h := hSb_succ (3 * k + 3)
        rw [show (↑(3 * k + 3) : ℤ) - 1 = 3 * k + 2 by omega] at h
        simpa [show (↑(3 * k + 3) : ℤ) = 3 * k + 3 by omega] using h
      have hb4 : Sb (3 * k + 4) = Sb (3 * k + 3) + b (3 * k + 4) := by
        have h := hSb_succ (3 * k + 4)
        rw [show (↑(3 * k + 4) : ℤ) - 1 = 3 * k + 3 by omega] at h
        simpa [show (↑(3 * k + 4) : ℤ) = 3 * k + 4 by omega] using h
      have hb5 : Sb (3 * ↑(k + 1) + 2) = Sb (3 * k + 4) + b (3 * k + 5) := by
        have h := hSb_succ (3 * k + 5)
        rw [show (↑(3 * k + 5) : ℤ) - 1 = 3 * k + 4 by omega] at h
        simpa [show (↑(3 * k + 5) : ℤ) = 3 * ↑(k + 1) + 2 by omega] using h
      have hnc : Snc ↑(k + 1) = Snc k + neg_c (k + 1) := by
        have h := hSnc_succ (k + 1)
        rw [show (↑(k + 1) : ℤ) - 1 = k by omega] at h
        exact h
      have hblk := hb_block (k + 1)
      have hmul : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [hmul] at hblk
      dsimp [neg_c] at hnc
      rw [show (k : ℤ) + 1 = ↑(k + 1) by omega] at hnc
      linarith
  have hb_bound : ∀ m : ℕ, |b (3 * m + 1)| ≤ 1 / (m + 1 : ℝ) ∧ |b (3 * m + 2)| ≤ 1 / (m + 1 : ℝ) := by
    intro m
    have h1 : f_7_4_4 (3 * m + 1) = 4 * m + 1 := by dsimp [f_7_4_4]; split_ifs <;> omega
    have h2 : f_7_4_4 (3 * m + 2) = 4 * m + 3 := by dsimp [f_7_4_4]; split_ifs <;> omega
    dsimp [b, a_7_4_4]
    rw [h1, h2]
    constructor
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
  have hpartial_diff : ∀ N : ℤ, N ≥ 0 →
      |Sb N - Snc (N.toNat / 3)| ≤ 2 / ((N.toNat / 3 : ℕ) + 1 : ℝ) := by
    intro N hN
    set k := N.toNat / 3
    change |Sb N - Snc k| ≤ 2 / (k + 1 : ℝ)
    rw [← hpartial_block k]
    rcases (show N.toNat % 3 = 0 ∨ N.toNat % 3 = 1 ∨ N.toNat % 3 = 2 by omega) with h | h | h
    · have hN0 : N = 3 * k := by omega
      have h1 : Sb (3 * k + 1) = Sb (3 * k) + b (3 * k + 1) := by
        have h' := hSb_succ (3 * k + 1)
        rw [show (↑(3 * k + 1) : ℤ) - 1 = 3 * k by omega] at h'
        simpa [show (↑(3 * k + 1) : ℤ) = 3 * k + 1 by omega] using h'
      have h2 : Sb (3 * k + 2) = Sb (3 * k + 1) + b (3 * k + 2) := by
        have h' := hSb_succ (3 * k + 2)
        rw [show (↑(3 * k + 2) : ℤ) - 1 = 3 * k + 1 by omega] at h'
        simpa [show (↑(3 * k + 2) : ℤ) = 3 * k + 2 by omega] using h'
      rw [hN0, h2, h1]
      have heq : Sb (3 * k) - (Sb (3 * k) + b (3 * k + 1) + b (3 * k + 2)) =
          -(b (3 * k + 1) + b (3 * k + 2)) := by ring
      rw [heq, abs_neg]
      calc
        |b (3 * k + 1) + b (3 * k + 2)| ≤ |b (3 * k + 1)| + |b (3 * k + 2)| := abs_add_le _ _
        _ ≤ 1 / (k + 1 : ℝ) + 1 / (k + 1 : ℝ) := add_le_add (hb_bound k).1 (hb_bound k).2
        _ = 2 / (k + 1 : ℝ) := by ring
    · have hN1 : N = 3 * k + 1 := by omega
      have h2 : Sb (3 * k + 2) = Sb (3 * k + 1) + b (3 * k + 2) := by
        have h' := hSb_succ (3 * k + 2)
        rw [show (↑(3 * k + 2) : ℤ) - 1 = 3 * k + 1 by omega] at h'
        simpa [show (↑(3 * k + 2) : ℤ) = 3 * k + 2 by omega] using h'
      rw [hN1, h2]
      have heq : Sb (3 * k + 1) - (Sb (3 * k + 1) + b (3 * k + 2)) =
          -b (3 * k + 2) := by ring
      rw [heq, abs_neg]
      calc
        |b (3 * k + 2)| ≤ 1 / (k + 1 : ℝ) := (hb_bound k).2
        _ ≤ 2 / (k + 1 : ℝ) := by
          apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · have hN2 : N = 3 * k + 2 := by omega
      rw [hN2, sub_self, abs_zero]
      positivity
  refine ⟨(neg_c : Series).sum, by linarith, ?_⟩
  rw [Series.convergesTo, Metric.tendsto_atTop]
  intro ε hε
  have htend := Series.convergesTo_sum hneg_c_conv
  rw [Series.convergesTo, Metric.tendsto_atTop] at htend
  obtain ⟨K₁, hK₁⟩ := htend (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / (ε / 2))
  use 3 * max K₁.toNat K₂
  intro N hN
  have hN0 : N ≥ 0 := by omega
  set k := N.toNat / 3
  have hk1 : (k : ℤ) ≥ K₁ := by omega
  have hk2 : k ≥ K₂ := by omega
  have hdist1 : |Sb N - Snc k| < ε / 2 := by
    have hdiff := hpartial_diff N hN0
    have hlt : 2 / ((k : ℝ) + 1) < ε / 2 := by
      have hk2' : (K₂ : ℝ) ≤ k := by exact_mod_cast hk2
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h2 : 2 < (ε / 2) * K₂ := by linarith [(div_lt_iff₀ (half_pos hε)).mp hK₂]
      nlinarith
    exact lt_of_le_of_lt hdiff hlt
  have hdist2 : |Snc k - (neg_c : Series).sum| < ε / 2 := by
    simpa [Real.dist_eq] using hK₁ k hk1
  rw [Real.dist_eq]
  change |Sb N - (neg_c : Series).sum| < ε
  calc
    |Sb N - (neg_c : Series).sum|
      ≤ |Sb N - Snc k| + |Snc k - (neg_c : Series).sum| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist1 hdist2
    _ = ε := by ring

theorem Series.ex_7_4_4'_conv : (fun n ↦ a_7_4_4 (f_7_4_4 n) :Series).converges := by
  -- [Exercise solution]
  obtain ⟨L, _, hL⟩ := Series.ex_7_4_4'_aux
  exact ⟨L, hL⟩

theorem Series.ex_7_4_4'_sum : (fun n ↦ a_7_4_4 (f_7_4_4 n) :Series).sum < 0 := by
  -- [Exercise solution]
  obtain ⟨L, hLneg, hL⟩ := Series.ex_7_4_4'_aux
  rw [Series.sum_of_converges hL]
  exact hLneg

/-- Exercise 7.4.1 -/
theorem Series.absConverges_of_subseries {a:ℕ → ℝ} (ha: (a:Series).absConverges) {f: ℕ → ℕ} (hf: StrictMono f) :
  (fun n ↦ a (f n):Series).absConverges := by
  -- [Exercise solution]
  let af : ℕ → ℝ := fun n ↦ a (f n)
  have haf_nonneg : (af : Series).abs.nonneg := by
    intro n
    by_cases hn : n ≥ 0 <;> simp [hn]
  have ha_nonneg : (a : Series).abs.nonneg := by
    intro n
    by_cases hn : n ≥ 0 <;> simp [hn]
  have hpartial_abs : ∀ (b : ℕ → ℝ) (N : ℤ), N ≥ 0 →
      (b : Series).abs.partial N = ∑ n ∈ Finset.Iic N.toNat, |b n| := by
    intro b N hN
    simp only [Series.partial]
    rw [← Series.sum_eq_sum (fun n ↦ |b n|) hN]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp [hn.1]
  rw [Series.absConverges, Series.converges_of_nonneg_iff haf_nonneg]
  obtain ⟨Q, hQ⟩ := (Series.converges_of_nonneg_iff ha_nonneg).mp ha
  use Q
  intro M
  by_cases hM : M ≥ 0
  swap
  · have hM' : M < 0 := by omega
    rw [Series.partial_of_lt (by simp; exact hM')]
    have hQ0 := hQ (-1)
    rw [Series.partial_of_lt (by simp)] at hQ0
    exact hQ0
  calc
    (af : Series).abs.partial M
      = ∑ m ∈ Finset.Iic M.toNat, |a (f m)| := hpartial_abs af M hM
    _ = ∑ n ∈ (Finset.Iic M.toNat).image f, |a n| := by
        symm
        apply Finset.sum_image
        intro x _ y _ hxy
        exact hf.injective hxy
    _ ≤ ∑ n ∈ Finset.Iic (f M.toNat), |a n| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_image, Finset.mem_Iic] at hn ⊢
          obtain ⟨m, hm, rfl⟩ := hn
          exact hf.monotone hm
        · intro i _ _
          exact abs_nonneg _
    _ = (a : Series).abs.partial (f M.toNat) := (hpartial_abs a (f M.toNat) (by positivity)).symm
    _ ≤ Q := hQ (f M.toNat)

/--
{given -show}`n : ℕ`
Exercise 7.4.2 : reprove Proposition 7.4.3 using Proposition 7.4.1, Proposition 7.2.14,
and expressing {lean}`a n` as the difference of {lean}`a n + |a n|` and {lean}`|a n|`.
-/
theorem Series.absConverges_of_permute' {a:ℕ → ℝ} (ha : (a:Series).absConverges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n):Series).absConverges  ∧ (a:Series).sum = (fun n ↦ a (f n):Series).sum := by
  -- [Exercise solution]
  let b : ℕ → ℝ := fun n ↦ a n + |a n|
  let c : ℕ → ℝ := fun n ↦ |a n|
  have hc_eq : (c : Series) = (a : Series).abs := by
    ext n
    · rfl
    · by_cases hn : 0 ≤ n <;> simp [hn, c]
  have hc_nonneg : (c : Series).nonneg := by
    intro n
    by_cases hn : 0 ≤ n <;> simp [hn, c]
  have hb_nonneg : (b : Series).nonneg := by
    intro n
    by_cases hn : 0 ≤ n <;> simp [hn, b]
    linarith [neg_abs_le (a n.toNat)]
  have hc_conv : (c : Series).converges := by
    rw [hc_eq]
    exact ha
  have ha_conv : (a : Series).converges := Series.converges_of_absConverges ha
  have hb_eq : (b : Series) = (a : Series) + (c : Series) := by
    rw [Series.add_coe]
  have hb_add := Series.add ha_conv hc_conv
  rw [← hb_eq] at hb_add
  obtain ⟨hb_conv, hb_sum⟩ := hb_add
  have hb_perm := Series.converges_of_permute_nonneg hb_nonneg hb_conv hf
  have hc_perm := Series.converges_of_permute_nonneg hc_nonneg hc_conv hf
  have haf_abs_eq : (fun n ↦ a (f n) : Series).abs = (fun n ↦ c (f n) : Series) := by
    ext n
    · rfl
    · by_cases hn : 0 ≤ n <;> simp [hn, c]
  have haf_eq : (fun n ↦ a (f n) : Series) = (fun n ↦ b (f n) : Series) - (fun n ↦ c (f n) : Series) := by
    rw [Series.sub_coe (fun n ↦ b (f n)) (fun n ↦ c (f n))]
    ext n
    · rfl
    · by_cases hn : 0 ≤ n <;> simp [hn, b, c]
  have haf_sub := Series.sub hb_perm.1 hc_perm.1
  rw [← haf_eq] at haf_sub
  constructor
  · rw [Series.absConverges, haf_abs_eq]
    exact hc_perm.1
  · linarith [hb_sum, hb_perm.2, hc_perm.2, haf_sub.2]

end Chapter7
