import Mathlib.Tactic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Analysis.Section_6_1
import Analysis.Section_6_epilogue
import Analysis.Section_7_2

/-!
# Analysis I, Section 7.3: Sums of non-negative numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Equivalent characterizations of convergence of nonnegative series.
- Cauchy condensation test.

-/

namespace Chapter7

open Real

abbrev Series.nonneg (s: Series) : Prop := ∀ n, s.seq n ≥ 0

abbrev Series.partial_of_nonneg {s: Series} (h: s.nonneg) : Monotone s.partial := by
  -- [Exercise solution]
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
  intro n _ _
  exact h n

/-- Proposition 7.3.1 -/
theorem Series.converges_of_nonneg_iff {s: Series} (h: s.nonneg) : s.converges ↔ ∃ M, ∀ N, s.partial N ≤ M := by
  -- This broadly follows the argument in the text, though for one direction I choose to use Mathlib routines rather than Chapter6 results.
  constructor
  . intro hconv
    set S : Chapter6.Sequence := ⟨ s.m, s.partial, by intro n hn; simp [Series.partial, hn] ⟩
    have : S.IsBounded := by
      apply S.bounded_of_convergent
      rw [Chapter6.Sequence.converges_iff_Tendsto']
      grind
    obtain ⟨M, hpos, hM⟩ := this
    use M; peel hM with N hM
    exact (le_abs_self _).trans hM
  intro hbound
  obtain hinfin | hfin := tendsto_atTop_of_monotone (partial_of_nonneg h)
  . obtain ⟨M, hM⟩ := hbound
    obtain ⟨N, hN⟩ := (hinfin.eventually_gt_atTop M).exists
    grind
  assumption

theorem Series.sum_of_nonneg_lt {s: Series} (h: s.nonneg) {M:ℝ} (hM: ∀ N, s.partial N ≤ M) : s.sum ≤ M := by
  have : ∃ M, ∀ N, s.partial N ≤ M  := by use M
  rw [←converges_of_nonneg_iff h] at this; simp [sum, this]
  have hconv := this.choose_spec; simp [convergesTo] at hconv; exact le_of_tendsto' hconv hM

theorem Series.partial_le_sum_of_nonneg {s: Series} (hnon: s.nonneg) (hconv: s.converges) (N : ℤ) :
  s.partial N ≤ s.sum := by
  apply (partial_of_nonneg hnon).ge_of_tendsto
  simp [sum, hconv]; exact hconv.choose_spec

/-- Some useful nonnegativity lemmas for later applications. -/
theorem Series.partial_nonneg {s: Series} (hnon: s.nonneg) (N : ℤ) : 0 ≤ s.partial N := by
  simp [Series.partial]; apply Finset.sum_nonneg; aesop

theorem Series.sum_of_nonneg {s:Series} (hnon: s.nonneg) : 0 ≤ s.sum := by
  by_cases h: s.converges <;> simp [Series.sum, h]
  exact ge_of_tendsto' h.choose_spec (partial_nonneg hnon)

/-- Corollary 7.3.2 (Comparison test) / Exercise 7.3.1 -/
theorem Series.converges_of_le {s t: Series} (hm: s.m = t.m) (hcomp: ∀ n ≥ s.m, |s.seq n| ≤ t.seq n) (hconv : t.converges) : s.absConverges ∧ |s.sum| ≤ s.abs.sum ∧ s.abs.sum ≤ t.sum := by
  -- [Exercise solution]
  have hs_nonneg : s.abs.nonneg := by
    intro n
    by_cases hn : n ≥ s.m <;> simp [hn]
  have ht_nonneg : t.nonneg := by
    intro n
    by_cases hn : n ≥ s.m
    · exact (abs_nonneg _).trans (hcomp n hn)
    · rw [t.vanish n (hm ▸ lt_of_not_ge hn)]
  have hpart : ∀ N, s.abs.partial N ≤ t.sum := by
    intro N
    have hle : s.abs.partial N ≤ t.partial N := by
      simp only [Series.partial]
      rw [← hm]
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Icc] at hn
      simp [hn.1, hcomp n hn.1]
    exact hle.trans (partial_le_sum_of_nonneg ht_nonneg hconv N)
  have habs : s.absConverges := (converges_of_nonneg_iff hs_nonneg).mpr ⟨t.sum, hpart⟩
  exact ⟨habs, abs_le habs, sum_of_nonneg_lt hs_nonneg hpart⟩

theorem Series.diverges_of_ge {s t: Series} (hm: s.m = t.m) (hcomp: ∀ n ≥ s.m, |s.seq n| ≤ t.seq n) (hdiv: ¬ s.absConverges) : t.diverges := by
  -- [Exercise solution]
  intro hconv
  exact hdiv (converges_of_le hm hcomp hconv).1

/-- Lemma 7.3.3 (Geometric series) / Exercise 7.3.2 -/
theorem Series.converges_geom {x: ℝ} (hx: |x| < 1) : (fun n ↦ x ^ n : Series).convergesTo (1 / (1 - x)) := by
  -- [Exercise solution]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_abs_self x) hx))
  have hpart : ∀ N : ℤ, N ≥ 0 → (fun n ↦ x ^ n : Series).partial N = (1 - x ^ (N.toNat + 1)) / (1 - x) := by
    intro N hN
    simp only [Series.partial]
    have hIcc : Finset.Icc (0:ℤ) N = Finset.image Int.ofNat (Finset.range (N.toNat + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Int.ofNat_eq_natCast]
      constructor
      · intro ⟨hk0, hkN⟩
        exact ⟨k.toNat, by omega, Int.toNat_of_nonneg hk0⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)]
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    apply eq_div_of_mul_eq h1x
    rw [mul_comm, show 1 - x = -(x - 1) by ring, neg_mul, mul_geom_sum]
    ring
  have htend_nat : Filter.atTop.Tendsto (fun n : ℕ ↦ x ^ n) (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
  have htend_idx : Filter.atTop.Tendsto (fun N : ℤ ↦ N.toNat + 1) Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b ↦ ⟨(b : ℤ), fun a ha ↦ by omega⟩)
  have htend_pow : Filter.atTop.Tendsto (fun N : ℤ ↦ x ^ (N.toNat + 1)) (nhds 0) :=
    htend_nat.comp htend_idx
  have htend_lim : Filter.atTop.Tendsto (fun N : ℤ ↦ (1 - x ^ (N.toNat + 1)) / (1 - x)) (nhds (1 / (1 - x))) := by
    have hlim : (1 - (0 : ℝ)) / (1 - x) = 1 / (1 - x) := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.sub htend_pow).div_const (1 - x)
  exact htend_lim.congr' (Filter.eventually_ge_atTop 0 |>.mono fun N hN ↦ (hpart N hN).symm)

theorem Series.absConverges_geom {x: ℝ} (hx: |x| < 1) : (fun n ↦ x ^ n : Series).absConverges := by
  -- [Exercise solution]
  have heq : (fun n ↦ x ^ n : Series).abs = (fun n ↦ |x| ^ n : Series) := by
    ext n
    · rfl
    · by_cases hn : n ≥ 0 <;> simp [hn, abs_pow]
  rw [Series.absConverges, heq]
  exact converges_of_convergesTo (converges_geom (by rwa [abs_abs]))

theorem Series.diverges_geom {x: ℝ} (hx: |x| ≥ 1) : (fun n ↦ x ^ n : Series).diverges := by
  -- [Exercise solution]
  apply diverges_of_nodecay
  intro hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  set n : ℤ := max N 0
  have hnN : n ≥ N := le_max_left N 0
  have hn0 : n ≥ 0 := le_max_right N 0
  have h1 : |(fun k ↦ x ^ k : Series).seq n| < 1 := by
    simpa [Real.dist_eq] using hN n hnN
  have h2 : 1 ≤ |(fun k ↦ x ^ k : Series).seq n| := by
    simp only [hn0, ↓reduceIte, abs_pow]
    exact one_le_pow₀ hx
  linarith

theorem Series.converges_geom_iff (x: ℝ) : (fun n ↦ x ^ n : Series).converges ↔ |x| < 1 := by
  -- [Exercise solution]
  constructor
  · intro hconv
    by_contra! hge
    exact diverges_geom hge hconv
  · intro hx
    exact converges_of_convergesTo (converges_geom hx)

/-- Proposition 7.3.4 (Cauchy criterion) -/
theorem Series.cauchy_criterion {s:Series} (hm: s.m = 1) (hs:s.nonneg) (hmono: ∀ n ≥ 1, s.seq (n+1) ≤ s.seq n) : s.converges ↔ (fun k ↦ 2^k * s.seq (2^k): Series).converges := by
  -- This proof is written to follow the structure of the original text.
  set t := (fun k ↦ 2^k * s.seq (2^k):Series)
  have ht: t.nonneg := by intro n; by_cases h: n ≥ 0 <;> simp [t,h]; grind
  have hmono' : ∀ n ≥ 1, ∀ m ≥ n, s.seq m ≤ s.seq n := by
    intro n hn m hm; obtain ⟨ k, rfl ⟩ := Int.le.dest hm; clear hm
    induction k with
    | zero => simp
    | succ k hk =>
      convert (hmono (n+k) (by grind)).trans hk using 2; grind
  have htm : t.m = 0 := by simp [t]
  rw [converges_of_nonneg_iff hs, converges_of_nonneg_iff ht]
  set S := s.partial
  set T := t.partial
  have Lemma_7_3_6 (K:ℕ) : S (2^(K+1) - 1) ≤ T K ∧ T K ≤ 2 * S (2^K) := by
    induction K with
    | zero => simp [S,T,Series.partial, hm, t]; grind
    | succ K hK =>
      observe h2K : 1 ≤ 2^K; observe h2K' : 1 ≤ 2^(K+1)
      obtain ⟨hK1, hK2⟩ := hK
      have claim1 : T (K + 1) = T K + 2^(K+1) * s.seq (2^(K+1)) := by apply t.partial_succ; grind
      have claim2a : S (2^(K+1)) ≥ S (2^K) + 2^K * s.seq (2^(K+1)) := calc
        _ = S (2^K) + ∑ n ∈ .Ioc (2^K) (2^(K+1)), s.seq n := by
          have : Disjoint (Finset.Icc s.m (2^K)) (Finset.Ioc (2^K) (2^(K+1))) := by
            rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp at hx hy; linarith
          convert Finset.sum_union this
          ext x; simp; constructor
          . intro ⟨h1, h2⟩; simp [h1, h2, le_or_gt]
          rintro (⟨ h1, h2 ⟩ | ⟨ h1, h2 ⟩)
          . simp [h1,pow_succ']; linarith
          simp [h2, hm]; grind
        _ ≥ S (2^K) + ∑ n ∈ .Ioc ((2:ℤ)^K) (2^(K+1)), s.seq (2^(K+1)) := by
          gcongr with n hn; simp at hn; exact hmono' _ (by grind) _ hn.2
        _ = _ := by simp [pow_succ']; left; ring_nf; norm_cast
      have claim2 : 2 * S (2^(K+1)) ≥ 2 * S (2^K) + 2^(K+1) * s.seq (2^(K+1)) := by
        nth_rewrite 2 [pow_succ']; grind
      have claim3 : S (2^(K+1+1) - 1) ≤ S (2^(K+1)-1) + 2^(K+1) * s.seq (2^(K+1)) := calc
        _ = S (2^(K+1)-1) + ∑ n ∈ .Icc (2^(K+1)) (2^(K+1+1)-1), s.seq n := by
          have : Disjoint (Finset.Icc s.m (2^(K+1)-1)) (Finset.Icc (2^(K+1)) (2^(K+1+1)-1)) := by
            rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp at hx hy; linarith
          convert Finset.sum_union this
          ext; simp; constructor
          . intro ⟨h1, h2⟩; simp [h1, h2]; omega
          rintro (⟨ h1, h2 ⟩ | ⟨ h1, h2 ⟩)
          . simp [h1, pow_succ' _ (K+1)]; linarith
          simp [h2, hm]; linarith
        _ ≤ S (2^(K+1)-1) + ∑ n ∈ .Icc ((2:ℤ)^(K+1)) (2^(K+1+1)-1), s.seq (2^(K+1)) := by
          gcongr with n hn; simp at hn; apply hmono' _ _ _ hn.1; linarith
        _ = _ := by simp [pow_succ']; left; ring_nf; norm_cast
      simp; constructor <;> grind
  constructor
  . intro ⟨ M, hM ⟩; use 2*M; intro N; obtain hN | hN := lt_or_ge N 0
    . simp [T, Series.partial, htm, hN]; convert hM 0; simp [S, Series.partial, hm]
    rw [Int.eq_natCast_toNat.mpr hN]; apply (Lemma_7_3_6 N.toNat).2.trans; grind
  intro ⟨ M, hM ⟩; use M; intro K'; obtain hK' | hK' := lt_or_ge K' 1
  . simp [S, Series.partial, hm, hK']; convert hM (-1); simp [T, Series.partial, htm]
  set K := (K'-1).toNat; have hK : K' = K + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; abel
  calc
    _ ≤ S (2 ^ (K+1) - 1) := by
      apply partial_of_nonneg hs; rw [hK]
      generalize K = n
      induction n with
      | zero => simp
      | succ n hn =>
        simp [pow_succ] at *; linarith
    _ ≤ T K := (Lemma_7_3_6 K).1
    _ ≤ M := hM K

/-- Corollary 7.3.7 -/
theorem Series.converges_qseries (q: ℝ) (hq: q > 0) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series).converges ↔ (q>1) := by
  -- This proof is written to follow the structure of the original text.
  set s := (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series)
  have hs : s.nonneg := by intro n; simp [s]; by_cases h : 1 ≤ n <;> simp [h]; positivity
  have hmono : ∀ n ≥ 1, s.seq (n+1) ≤ s.seq n := by
    intro n hn
    have hn1 : n ≥ 0 := by positivity
    have hn3 : n.toNat > 0 := by omega
    simp [s, hn, hn1]
    apply_rules [inv_anti₀, rpow_le_rpow] <;> try positivity
    simp
  rw [cauchy_criterion (by simp [s]) hs hmono]
  have (n:ℕ) : 2^n * s.seq (2^n) = (2^(1-q))^n := by
    have : 1 ≤ (2:ℤ)^n := by norm_cast; exact Nat.one_le_two_pow
    simp [s, this]
    rw [←rpow_neg, mul_comm, ←rpow_add_one, rpow_pow_comm] <;> (try positivity); grind
  simp [this, converges_geom_iff]
  rw [abs_of_nonneg, rpow_lt_one_iff_of_pos] <;> try positivity
  simp

/-- Remark 7.3.8 -/
theorem Series.zeta_eq {q:ℝ} (hq: q > 1) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series).sum = riemannZeta q := by
  -- `riemannZeta` is defined over the complex numbers, so some preliminary work is needed to specialize to the reals.
  set L := ∑' n:ℕ, 1 / (n+1:ℝ)^q
  have hL : L = riemannZeta q := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_cast)]
    convert Complex.ofReal_tsum _ with n
    simp [Complex.ofReal_cpow (x := n+1) (by positivity) _]
  rw [←hL]
  norm_cast; apply sum_of_converges
  have : Summable (fun (n : ℕ)↦ 1 / (n+1:ℝ) ^ q) := by
    convert (summable_one_div_nat_add_rpow 1 q).mpr hq using 4 with n
    rw [abs_of_nonneg]; positivity
  have tail (a: ℤ → ℝ) (L:ℝ) : Filter.atTop.Tendsto a (nhds L) ↔ Filter.atTop.Tendsto (fun n:ℕ ↦ a n) (nhds L) := by
    convert Filter.tendsto_map'_iff (g:= fun n:ℕ ↦ (n:ℤ) )
    · simp
    · rfl
  unfold convergesTo
  rw [tail _ L]
  convert Summable.tendsto_sum_tsum_nat this with n
  simp [Series.partial]
  set e : ℕ ↪ ℤ := {
    toFun n := n+1
    inj' := show Function.Injective _ by intro a b h; simpa using h
  }
  convert Finset.sum_map _ e _ using 2 with n _ m hm
  . ext x; simp [e]; constructor
    . intro ⟨ _, _ ⟩; use (x-1).toNat; omega
    grind
  simp [e]

theorem Series.Basel_problem :  (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ 2 : Series).sum = Real.pi ^ 2 / 6 := by
  have := zeta_eq (show 2 > 1 by norm_num)
  simp [Complex.ofReal_ofNat, riemannZeta_two] at this
  simpa [←Complex.ofReal_inj]

/-- Exercise 7.3.3 -/
theorem Series.nonneg_sum_zero {a:ℕ → ℝ} (ha: (a:Series).nonneg) (hconv: (a:Series).converges) : (a:Series).sum = 0 ↔ ∀ n, a n = 0 := by
  -- [Exercise solution]
  constructor
  · intro hsum n
    have hle_part : a n ≤ (a:Series).partial (n : ℤ) := by
      rw [← Series.eval_coe a n]
      exact Finset.single_le_sum (fun k _ ↦ ha k) (by simp)
    have hle_sum : (a:Series).partial (n : ℤ) ≤ (a:Series).sum :=
      partial_le_sum_of_nonneg ha hconv (n : ℤ)
    have hnonneg : 0 ≤ a n := by
      rw [← Series.eval_coe a n]
      exact ha (n : ℤ)
    linarith
  · intro hzero
    have hpart : ∀ N : ℤ, (a:Series).partial N = 0 := by
      intro N
      simp only [Series.partial]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Icc] at hk
      simp [hk.1, hzero]
    have htend : (a:Series).convergesTo 0 := by
      unfold Series.convergesTo
      have : (a:Series).partial = fun _ ↦ 0 := funext hpart
      rw [this]
      exact tendsto_const_nhds
    exact sum_of_converges htend


end Chapter7
