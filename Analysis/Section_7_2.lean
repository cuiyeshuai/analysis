import Mathlib.Tactic
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Analysis I, Section 7.2: Infinite series

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Formal series and their limits.
- Absolute convergence; basic series laws.

-/

namespace Chapter7

open BigOperators

/--
  Definition 7.2.1 (Formal infinite series). This is similar to Chapter 6 sequence, but is
  manipulated differently. As with Chapter 5, we will start series from 0 by default.
-/
@[ext]
structure Series where
  m : ℤ
  seq : ℤ → ℝ
  vanish : ∀ n < m, seq n = 0

/-- Functions from ℕ to ℝ can be thought of as series. -/
instance Series.instCoe : Coe (ℕ → ℝ) Series where
  coe := fun a ↦ {
    m := 0
    seq n := if n ≥ 0 then a n.toNat else 0
    vanish := by grind
  }

@[simp]
theorem Series.eval_coe (a: ℕ → ℝ) (n: ℕ) : (a: Series).seq n = a n := by simp

abbrev Series.mk' {m:ℤ} (a: { n // n ≥ m } → ℝ) : Series where
  m := m
  seq n := if h : n ≥ m then a ⟨n, h⟩ else 0
  vanish := by grind

theorem Series.eval_mk' {m:ℤ} (a : { n // n ≥ m } → ℝ) {n : ℤ} (h:n ≥ m) :
    (Series.mk' a).seq n = a ⟨ n, h ⟩ := by simp [h]

/-- Definition 7.2.2 (Convergence of series) -/
noncomputable abbrev Series.partial (s : Series) (N:ℤ) : ℝ := ∑ n ∈ Finset.Icc s.m N, s.seq n

theorem Series.partial_succ (s : Series) {N:ℤ} (h: N ≥ s.m-1) : s.partial (N+1) = s.partial N + s.seq (N+1) := by
  unfold Series.partial
  rw [add_comm (s.partial N) _]
  convert Finset.sum_insert (show N+1 ∉ Finset.Icc s.m N by simp)
  symm; apply Finset.insert_Icc_right_eq_Icc_add_one; linarith

theorem Series.partial_of_lt {s : Series} {N:ℤ} (h: N < s.m) : s.partial N = 0 := by
  unfold Series.partial
  rw [Finset.sum_eq_zero]
  intro n hn; simp at hn; grind

abbrev Series.convergesTo (s : Series) (L:ℝ) : Prop := Filter.atTop.Tendsto (s.partial) (nhds L)

abbrev Series.converges (s : Series) : Prop := ∃ L, s.convergesTo L

abbrev Series.diverges (s : Series) : Prop := ¬s.converges

open Classical in
noncomputable abbrev Series.sum (s : Series) : ℝ := if h : s.converges then h.choose else 0

theorem Series.converges_of_convergesTo {s : Series} {L:ℝ} (h: s.convergesTo L) :
    s.converges := by use L

/-- Remark 7.2.3 -/
theorem Series.sum_of_converges {s : Series} {L:ℝ} (h: s.convergesTo L) : s.sum = L := by
  simp [sum, converges_of_convergesTo h]
  exact tendsto_nhds_unique ((converges_of_convergesTo h).choose_spec) h

theorem Series.convergesTo_uniq {s : Series} {L L':ℝ} (h: s.convergesTo L) (h': s.convergesTo L') :
    L = L' := tendsto_nhds_unique h h'

theorem Series.convergesTo_sum {s : Series} (h: s.converges) : s.convergesTo s.sum := by
  simp [sum, h]; exact h.choose_spec

/-- Example 7.2.4 -/
noncomputable abbrev Series.example_7_2_4 := mk' (m := 1) (fun n ↦ (2:ℝ)^(-n:ℤ))

theorem Series.example_7_2_4a {N:ℤ} (hN: N ≥ 1) : example_7_2_4.partial N = 1 - (2:ℝ)^(-N) := by
  -- [Exercise solution]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show N - 1 ≥ 0 by omega)
  rw [show N = 1 + (k : ℤ) by omega]
  clear hk
  induction k with
  | zero =>
    unfold Series.partial
    simp
    norm_num
  | succ k ih =>
    rw [show 1 + ((k + 1 : ℕ) : ℤ) = (1 + (k : ℤ)) + 1 by push_cast; ring]
    rw [Series.partial_succ _ (by simp; omega), ih, Series.eval_mk' _ (by omega)]
    have h2 : (2:ℝ)^(-(1 + (k : ℤ))) = 2 * (2:ℝ)^(-((1 + (k : ℤ)) + 1)) := by
      have : -(1 + (k : ℤ)) = 1 + -((1 + (k : ℤ)) + 1) := by ring
      rw [this, zpow_add₀ (by norm_num)]
      norm_num
    linarith

theorem Series.example_7_2_4b : example_7_2_4.convergesTo 1 := by
  -- [Exercise solution]
  rw [Series.convergesTo, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  use max (K : ℤ) 1
  intro N hN
  rw [example_7_2_4a (by omega), Real.dist_eq]
  have h1 : |1 - (2:ℝ)^(-N) - 1| = (2:ℝ)^(-N) := by
    rw [show 1 - (2:ℝ)^(-N) - 1 = -((2:ℝ)^(-N)) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [h1]
  have h2 : (2:ℝ)^(-N) ≤ (2:ℝ)^(-(K : ℤ)) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  have h3 : (2:ℝ)^(-(K : ℤ)) = (1 / 2 : ℝ) ^ K := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  linarith

theorem Series.example_7_2_4c : example_7_2_4.sum = 1 :=
  -- [Exercise solution]
  Series.sum_of_converges example_7_2_4b

noncomputable abbrev Series.example_7_2_4' := mk' (m := 1) (fun n ↦ (2:ℝ)^(n:ℤ))

theorem Series.example_7_2_4'a {N:ℤ} (hN: N ≥ 1) : example_7_2_4'.partial N = (2:ℝ)^(N+1) - 2 := by
  -- [Exercise solution]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show N - 1 ≥ 0 by omega)
  rw [show N = 1 + (k : ℤ) by omega]
  clear hk
  induction k with
  | zero =>
    unfold Series.partial
    simp
    norm_num
  | succ k ih =>
    rw [show 1 + ((k + 1 : ℕ) : ℤ) = (1 + (k : ℤ)) + 1 by push_cast; ring]
    rw [Series.partial_succ _ (by simp; omega), ih, Series.eval_mk' _ (by omega)]
    have h2 : (2:ℝ)^(((1 + (k : ℤ)) + 1) + 1) = 2 * (2:ℝ)^((1 + (k : ℤ)) + 1) := by
      rw [show ((1 + (k : ℤ)) + 1) + 1 = 1 + ((1 + (k : ℤ)) + 1) by ring, zpow_add₀ (by norm_num)]
      norm_num
    linarith

theorem Series.example_7_2_4'b : example_7_2_4'.diverges := by
  -- [Exercise solution]
  intro ⟨L, hL⟩
  rw [Series.convergesTo, Metric.tendsto_atTop] at hL
  obtain ⟨M, hM⟩ := hL 1 zero_lt_one
  set N := max M 1
  have hN1 : N ≥ 1 := le_max_right M 1
  have hNM : N ≥ M := le_max_left M 1
  have h1 : dist (example_7_2_4'.partial N) L < 1 := hM N hNM
  have h2 : dist (example_7_2_4'.partial (N + 1)) L < 1 := hM (N + 1) (by omega)
  have hdiff : |example_7_2_4'.partial (N + 1) - example_7_2_4'.partial N| < 2 := by
    rw [Real.dist_eq] at h1 h2
    calc |example_7_2_4'.partial (N + 1) - example_7_2_4'.partial N|
        = |(example_7_2_4'.partial (N + 1) - L) - (example_7_2_4'.partial N - L)| := by ring_nf
      _ ≤ |example_7_2_4'.partial (N + 1) - L| + |example_7_2_4'.partial N - L| := abs_sub _ _
      _ < 1 + 1 := add_lt_add h2 h1
      _ = 2 := by norm_num
  have hseq : example_7_2_4'.partial (N + 1) - example_7_2_4'.partial N = (2:ℝ)^(N + 1) := by
    rw [Series.partial_succ _ (by simp; omega), Series.eval_mk' _ (by omega)]
    ring
  have hge : (2:ℝ)^(2:ℤ) ≤ (2:ℝ)^(N + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [hseq, abs_of_pos (by positivity)] at hdiff
  norm_num at hge
  linarith

/-- Proposition 7.2.5 / Exercise 7.2.2 -/
theorem Series.converges_iff_tail_decay (s:Series) :
    s.converges ↔ ∀ ε > 0, ∃ N ≥ s.m, ∀ p ≥ N, ∀ q ≥ N, |∑ n ∈ Finset.Icc p q, s.seq n| ≤ ε := by
  -- [Exercise solution]
  have h_split : ∀ p q : ℤ, s.m ≤ p → p ≤ q →
      ∑ n ∈ Finset.Icc p q, s.seq n = s.partial q - s.partial (p - 1) := by
    intro p q hp hpq
    unfold Series.partial
    have h_union : Finset.Icc s.m (p - 1) ∪ Finset.Icc p q = Finset.Icc s.m q := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have h_disj : Disjoint (Finset.Icc s.m (p - 1)) (Finset.Icc p q) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [← h_union, Finset.sum_union h_disj]
    ring
  constructor
  · intro ⟨L, hL⟩ ε hε
    rw [Series.convergesTo, Metric.tendsto_atTop] at hL
    obtain ⟨N₀, hN₀⟩ := hL (ε / 2) (half_pos hε)
    use max (N₀ + 1) s.m, le_max_right _ _
    intro p hp q hq
    by_cases hpq : p ≤ q
    · rw [h_split p q (by omega) hpq]
      have hq' := hN₀ q (by omega)
      have hp' := hN₀ (p - 1) (by omega)
      rw [Real.dist_eq] at hq' hp'
      calc |s.partial q - s.partial (p - 1)|
          = |(s.partial q - L) - (s.partial (p - 1) - L)| := by ring_nf
        _ ≤ |s.partial q - L| + |s.partial (p - 1) - L| := abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (le_of_lt hq') (le_of_lt hp')
        _ = ε := add_halves ε
    · have hempty : Finset.Icc p q = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, abs_zero]
      exact le_of_lt hε
  · intro h
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hNm, hN⟩ := h (ε / 2) (half_pos hε)
    use N
    intro m hm n hn
    rcases le_total m n with hmn | hnm
    · rw [Real.dist_eq, abs_sub_comm]
      rw [show s.partial n - s.partial m = ∑ k ∈ Finset.Icc (m + 1) n, s.seq k by
        by_cases hmn' : m + 1 ≤ n
        · rw [h_split (m + 1) n (by omega) hmn']
          simp
        · have heq : n = m := by omega
          subst heq
          simp]
      calc |∑ k ∈ Finset.Icc (m + 1) n, s.seq k| ≤ ε / 2 := hN (m + 1) (by omega) n hn
        _ < ε := half_lt_self hε
    · rw [Real.dist_eq]
      rw [show s.partial m - s.partial n = ∑ k ∈ Finset.Icc (n + 1) m, s.seq k by
        by_cases hnm' : n + 1 ≤ m
        · rw [h_split (n + 1) m (by omega) hnm']
          simp
        · have heq : m = n := by omega
          subst heq
          simp]
      calc |∑ k ∈ Finset.Icc (n + 1) m, s.seq k| ≤ ε / 2 := hN (n + 1) (by omega) m hm
        _ < ε := half_lt_self hε

/-- Corollary 7.2.6 (Zero test) / Exercise 7.2.3 -/
theorem Series.decay_of_converges {s:Series} (h: s.converges) :
    Filter.atTop.Tendsto s.seq (nhds 0) := by
  -- [Exercise solution]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, _, hN⟩ := (converges_iff_tail_decay s).mp h (ε / 2) (half_pos hε)
  use N
  intro n hn
  rw [Real.dist_eq, sub_zero]
  have h1 := hN n hn n hn
  rw [Finset.Icc_self, Finset.sum_singleton] at h1
  linarith

theorem Series.diverges_of_nodecay {s:Series} (h: ¬ Filter.atTop.Tendsto s.seq (nhds 0)) :
    s.diverges := by
  -- [Exercise solution]
  intro hc
  exact h (decay_of_converges hc)

/-- Example 7.2.7 -/
theorem Series.example_7_2_7 : ((fun _:ℕ ↦ (1:ℝ)):Series).diverges := by
  apply diverges_of_nodecay
  -- [Exercise solution]
  intro h
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN (max N 0) (le_max_left N 0)
  rw [Real.dist_eq, sub_zero] at h1
  have hval : ((fun _:ℕ ↦ (1:ℝ)):Series).seq (max N 0) = 1 := by
    simp [le_max_right N 0]
  rw [hval] at h1
  norm_num at h1

theorem Series.example_7_2_7' : ((fun n:ℕ ↦ (-1:ℝ)^n):Series).diverges := by
  apply diverges_of_nodecay
  -- [Exercise solution]
  intro h
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN (max N 0) (le_max_left N 0)
  rw [Real.dist_eq, sub_zero] at h1
  have hval : ((fun n:ℕ ↦ (-1:ℝ)^n):Series).seq (max N 0) = (-1:ℝ)^((max N 0).toNat) := by
    simp [le_max_right N 0]
  rw [hval, abs_neg_one_pow] at h1
  norm_num at h1

/-- Definition 7.2.8 (Absolute convergence) -/
abbrev Series.abs (s:Series) : Series := mk' (m:=s.m) (fun n ↦ |s.seq n|)

abbrev Series.absConverges (s:Series) : Prop := s.abs.converges

abbrev Series.condConverges (s:Series) : Prop := s.converges ∧ ¬ s.absConverges

/-- Proposition 7.2.9 (Absolute convergence test) / Exercise 7.2.4 -/
theorem Series.converges_of_absConverges {s:Series} (h : s.absConverges) : s.converges := by
  -- [Exercise solution]
  rw [converges_iff_tail_decay]
  intro ε hε
  obtain ⟨N, hNm, hN⟩ := (converges_iff_tail_decay s.abs).mp h ε hε
  dsimp [Series.abs] at hNm
  use N, hNm
  intro p hp q hq
  calc |∑ n ∈ Finset.Icc p q, s.seq n|
      ≤ ∑ n ∈ Finset.Icc p q, |s.seq n| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.Icc p q, s.abs.seq n := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_Icc] at hn
        rw [Series.eval_mk' _ (by omega)]
    _ ≤ |∑ n ∈ Finset.Icc p q, s.abs.seq n| := le_abs_self _
    _ ≤ ε := hN p hp q hq

theorem Series.abs_le {s:Series} (h : s.absConverges) : |s.sum| ≤ s.abs.sum := by
  -- [Exercise solution]
  have hs : s.converges := converges_of_absConverges h
  have ht1 : Filter.atTop.Tendsto (fun N ↦ |s.partial N|) (nhds |s.sum|) :=
    (convergesTo_sum hs).abs
  have ht2 : Filter.atTop.Tendsto s.abs.partial (nhds s.abs.sum) :=
    convergesTo_sum h
  apply le_of_tendsto_of_tendsto ht1 ht2
  filter_upwards with N
  calc |s.partial N|
      = |∑ n ∈ Finset.Icc s.m N, s.seq n| := rfl
    _ ≤ ∑ n ∈ Finset.Icc s.m N, |s.seq n| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.Icc s.m N, s.abs.seq n := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_Icc] at hn
        rw [Series.eval_mk' _ hn.1]

/-- Proposition 7.2.12 (Alternating series test) -/
theorem Series.converges_of_alternating {m:ℤ} {a: { n // n ≥ m} → ℝ} (ha: ∀ n, a n ≥ 0)
  (ha': Antitone a) :
    ((mk' (fun n ↦ (-1)^(n:ℤ) * a n)).converges ↔ Filter.atTop.Tendsto a (nhds 0)) := by
  -- This proof is written to follow the structure of the original text.
  constructor
  . intro h; apply decay_of_converges at h
    rw [tendsto_iff_dist_tendsto_zero] at h ⊢
    rw [←Filter.tendsto_comp_val_Ici_atTop (a := m)] at h
    refine h.congr (fun n => ?_)
    simp [n.property]
  intro h
  unfold converges convergesTo
  set b := mk' fun n ↦ (-1) ^ (n:ℤ) * a n
  set S := b.partial
  have claim0 {N:ℤ} (hN: N ≥ m) : S (N+1) = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ := by
    convert b.partial_succ ?_; simp [b, show N+1 ≥ m by grind]; linarith
  have claim1 {N:ℤ} (hN: N ≥ m) : S (N+2) = S N + (-1)^(N+1) * (a ⟨ N+1, by grind ⟩ - a ⟨ N+2, by grind ⟩) := calc
      S (N+2) = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ + (-1)^(N+2) * a ⟨ N+2, by grind ⟩ := by
        simp_rw [←claim0 hN, show N+2=N+1+1 by abel]; apply claim0; linarith
      _ = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ + (-1) * (-1)^(N+1) * a ⟨ N+2, by grind ⟩ := by
        congr; rw [←zpow_one_add₀] <;> grind
      _ = _ := by ring
  have claim2 {N:ℤ} (hN: N ≥ m) (h': Odd N) : S (N+2) ≥ S N := by
    simp [claim1 hN, h'.add_one.neg_one_zpow]; apply ha'; simp
  have claim3 {N:ℤ} (hN: N ≥ m) (h': Even N) : S (N+2) ≤ S N := by
    simp [claim1 hN, h'.add_one.neg_one_zpow]; apply ha'; simp
  have why1 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k) ≤ S N := by
    -- [Exercise solution]
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_even : Even (N + 2 * (k : ℤ)) := h'.add (even_two_mul _)
      have hstep := claim3 (by omega) hk_even
      rw [show N + 2 * ↑(k + 1) = (N + 2 * (k : ℤ)) + 2 by push_cast; ring]
      linarith
  have why2 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k+1) ≥ S N - a ⟨ N+1, by grind ⟩ := by
    -- [Exercise solution]
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [claim0 hN, h'.add_one.neg_one_zpow]
      linarith
    | succ k ih =>
      have hk_odd : Odd (N + 2 * (k : ℤ) + 1) := (h'.add (even_two_mul _)).add_one
      have hstep := claim2 (by omega) hk_odd
      rw [show N + 2 * ↑(k + 1) + 1 = (N + 2 * (k : ℤ) + 1) + 2 by push_cast; ring]
      linarith
  have why3 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k+1) ≤ S (N+2*k) := by
    -- [Exercise solution]
    have hk_odd : Odd (N + 2 * (k : ℤ) + 1) := (h'.add (even_two_mul _)).add_one
    rw [claim0 (by omega), hk_odd.neg_one_zpow]
    have hnonneg : a ⟨N + 2 * ↑k + 1, by grind⟩ ≥ 0 := ha _
    linarith
  have claim4 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S N -
 a ⟨ N+1, by grind ⟩ ≤ S (N + 2*k + 1) ∧ S (N + 2*k + 1) ≤ S (N + 2*k) ∧ S (N + 2*k) ≤ S N := ⟨ ge_iff_le.mp (why2 hN h' k), why3 hN h' k, why1 hN h' k ⟩
  have why4 {N n:ℤ} (hN: N ≥ m) (h': Even N) (hn: n ≥ N) : S N - a ⟨ N+1, by grind ⟩ ≤ S n ∧ S n ≤ S N := by
    -- [Exercise solution]
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnj : n = N + j := by omega
    rw [hnj]
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have hc := claim4 hN h' k
      push_cast
      constructor <;> linarith
    · have hc := claim4 hN h' k
      push_cast
      rw [← add_assoc]
      constructor <;> linarith
  have why5 {ε:ℝ} (hε: ε > 0) : ∃ N, ∀ n ≥ N, ∀ m ≥ N, |S n - S m| ≤ ε := by
    -- [Exercise solution]
    have : Nonempty { n // n ≥ m } := ⟨⟨m, le_rfl⟩⟩
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N₀, hN₀⟩ := h ε hε
    set N : ℤ := if Even (N₀ : ℤ) then (N₀ : ℤ) else (N₀ : ℤ) + 1
    have hN_even : Even N := by
      dsimp [N]
      split_ifs with h0
      · exact h0
      · exact (Int.not_even_iff_odd.mp h0).add_one
    have hN_ge : N ≥ (N₀ : ℤ) := by
      dsimp [N]
      split_ifs <;> omega
    have hNm : N ≥ m := le_trans N₀.property hN_ge
    have ha_lt : a ⟨N + 1, by grind⟩ < ε := by
      have h1 := hN₀ ⟨N + 1, by grind⟩ (show (⟨N + 1, by grind⟩ : {n // n ≥ m}) ≥ N₀ by
        change (N₀ : ℤ) ≤ N + 1; omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha _)] at h1
      exact h1
    use N
    intro n hn m' hm'
    have h1 := why4 hNm hN_even hn
    have h2 := why4 hNm hN_even hm'
    rw [_root_.abs_le]
    constructor <;> linarith
  have : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε; obtain ⟨N, hN⟩ := why5 (half_pos hε); use N
    intro n hn; rw [Real.dist_eq]; linarith [hN n hn N (by simp)]
  exact cauchySeq_tendsto_of_complete this

/-- Example 7.2.13 -/
noncomputable abbrev Series.example_7_2_13 : Series := (mk' (m:=1) (fun n ↦ (-1:ℝ)^(n:ℤ) / (n:ℤ)))

theorem Series.example_7_2_13a : example_7_2_13.converges := by
  -- [Exercise solution]
  have heq : example_7_2_13 = mk' (m := 1) (fun n ↦ (-1:ℝ)^(n:ℤ) * (1 / (n:ℝ))) := by
    ext n
    · rfl
    · by_cases hn : n ≥ 1
      · rw [Series.eval_mk' _ hn, Series.eval_mk' _ hn, div_eq_mul_one_div]
      · dsimp [example_7_2_13, mk']
        simp [hn]
  rw [heq, Series.converges_of_alternating]
  · have : Nonempty { n // n ≥ (1 : ℤ) } := ⟨⟨1, le_rfl⟩⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    use ⟨(K : ℤ) + 1, by omega⟩
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℤ) := by
      have : (n : ℤ) ≥ 1 := n.property
      exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ))
    have hn_ge : ((K : ℤ) + 1 : ℝ) ≤ (n : ℤ) := by
      have : (K : ℤ) + 1 ≤ (n : ℤ) := hn
      exact_mod_cast this
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    calc 1 / ((n : ℤ) : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hn_ge
      _ < ε := hK
  · intro n
    have : (n : ℤ) ≥ 1 := n.property
    have : (0 : ℝ) ≤ (n : ℤ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ))
    positivity
  · intro i j hij
    have hi : (0 : ℝ) < (i : ℤ) := by
      have : (i : ℤ) ≥ 1 := i.property
      exact_mod_cast (by omega : (0 : ℤ) < (i : ℤ))
    apply one_div_le_one_div_of_le hi
    exact_mod_cast hij

theorem Series.example_7_2_13b : ¬ example_7_2_13.absConverges := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hNm, hN⟩ := (converges_iff_tail_decay example_7_2_13.abs).mp h (1 / 4) (by norm_num)
  dsimp [Series.abs] at hNm
  have hbound := hN (N + 1) (by omega) (2 * N) (by omega)
  have hsum : ∑ n ∈ Finset.Icc (N + 1) (2 * N), example_7_2_13.abs.seq n ≥ 1 / 2 := by
    have hterm : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
        example_7_2_13.abs.seq n ≥ 1 / (2 * (N : ℝ)) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn1 : n ≥ 1 := by omega
      rw [Series.eval_mk' _ (by dsimp [example_7_2_13]; exact hn1)]
      dsimp
      simp only [hn1, ite_true]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
      have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < 2 * N)
      rw [abs_div, abs_neg_one_zpow, abs_of_pos hnpos]
      apply one_div_le_one_div_of_le hnpos
      exact_mod_cast hn.2
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul] at hle
    have hcard : ((2 * N + 1 - (N + 1)).toNat : ℝ) = (N : ℝ) := by
      have : (2 * N + 1 - (N + 1)).toNat = N.toNat := by congr 1; omega
      rw [this]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N)
    rw [hcard] at hle
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hval : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp
    linarith
  have hpos : 0 ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N), example_7_2_13.abs.seq n := by
    linarith
  rw [abs_of_nonneg hpos] at hbound
  linarith

theorem Series.example_7_2_13c :  example_7_2_13.condConverges :=
  -- [Exercise solution]
  ⟨example_7_2_13a, example_7_2_13b⟩

instance Series.inst_add : Add Series where
  add a b := {
    m := min a.m b.m
    seq n := a.seq n + b.seq n
    vanish n hn := by simp [a.vanish n (by omega), b.vanish n (by omega)]
  }

theorem Series.add_coe (a b: ℕ → ℝ) : (a:Series) + (b:Series) = (fun n ↦ a n + b n) := by
  ext n; rfl
  change (a:Series).seq n + (b:Series).seq n = _
  by_cases h:n ≥ 0 <;> simp [h]

/-- Proposition 7.2.14 (a) (Series laws) / Exercise 7.2.5.  The {name}`convergesTo` form can be more convenient for applications. -/
theorem Series.convergesTo.add {s t:Series} {L M: ℝ} (hs: s.convergesTo L) (ht: t.convergesTo M) :
    (s + t).convergesTo (L + M) := by
  -- [Exercise solution]
  have hpartial : ∀ N : ℤ, (s + t).partial N = s.partial N + t.partial N := by
    intro N
    unfold Series.partial
    change ∑ n ∈ Finset.Icc (min s.m t.m) N, (s.seq n + t.seq n) = _
    rw [Finset.sum_add_distrib]
    have hs_eq : ∑ n ∈ Finset.Icc (min s.m t.m) N, s.seq n = ∑ n ∈ Finset.Icc s.m N, s.seq n := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hns; simp only [Finset.mem_Icc] at hn hns
        exact s.vanish n (by omega)
    have ht_eq : ∑ n ∈ Finset.Icc (min s.m t.m) N, t.seq n = ∑ n ∈ Finset.Icc t.m N, t.seq n := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hnt; simp only [Finset.mem_Icc] at hn hnt
        exact t.vanish n (by omega)
    rw [hs_eq, ht_eq]
  exact Filter.Tendsto.congr (fun N ↦ (hpartial N).symm) (Filter.Tendsto.add hs ht)

theorem Series.add {s t:Series} (hs: s.converges) (ht: t.converges) :
    (s + t).converges ∧ (s+t).sum = s.sum + t.sum := by
  -- [Exercise solution]
  have h := (convergesTo_sum hs).add (convergesTo_sum ht)
  exact ⟨converges_of_convergesTo h, sum_of_converges h⟩

instance Series.inst.smul : SMul ℝ Series where
  smul c s := {
    m := s.m
    seq n := if n ≥ s.m then c * s.seq n else 0
    vanish := by grind
  }

theorem Series.smul_coe (a: ℕ → ℝ) (c: ℝ) : (c • a:Series) = (fun n ↦ c * a n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h, HSMul.hSMul, SMul.smul]

/-- Proposition 7.2.14 (b) (Series laws) / Exercise 7.2.5.  The {name}`convergesTo` form can be more convenient for applications. -/
theorem Series.convergesTo.smul {s:Series} {L c: ℝ} (hs: s.convergesTo L) :
    (c • s).convergesTo (c * L) := by
  -- [Exercise solution]
  have hpartial : ∀ N : ℤ, (c • s).partial N = c * s.partial N := by
    intro N
    unfold Series.partial
    change ∑ n ∈ Finset.Icc s.m N, (if n ≥ s.m then c * s.seq n else 0) = c * ∑ n ∈ Finset.Icc s.m N, s.seq n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp [hn.1]
  exact Filter.Tendsto.congr (fun N ↦ (hpartial N).symm) (hs.const_mul c)

theorem Series.smul {c:ℝ} {s:Series} (hs: s.converges) :
    (c • s).converges ∧ (c • s).sum = c * s.sum := by
  -- [Exercise solution]
  have h := (convergesTo_sum hs).smul (c := c)
  exact ⟨converges_of_convergesTo h, sum_of_converges h⟩

/-- The corresponding API for subtraction was not in the textbook, but is useful in later sections, so is included here. -/
instance Series.inst_sub : Sub Series where
  sub a b := {
    m := min a.m b.m
    seq n := a.seq n - b.seq n
    vanish n hn := by simp [a.vanish n (by omega), b.vanish n (by omega)]
  }

theorem Series.sub_coe (a b: ℕ → ℝ) : (a:Series) - (b:Series) = (fun n ↦ a n - b n) := by
  ext n; rfl
  change (a:Series).seq n - (b:Series).seq n = _
  by_cases h:n ≥ 0 <;> simp [h]

theorem Series.convergesTo.sub {s t:Series} {L M: ℝ} (hs: s.convergesTo L) (ht: t.convergesTo M) :
    (s - t).convergesTo (L - M) := by
  -- [Exercise solution]
  have hpartial : ∀ N : ℤ, (s - t).partial N = s.partial N - t.partial N := by
    intro N
    unfold Series.partial
    change ∑ n ∈ Finset.Icc (min s.m t.m) N, (s.seq n - t.seq n) = _
    rw [Finset.sum_sub_distrib]
    have hs_eq : ∑ n ∈ Finset.Icc (min s.m t.m) N, s.seq n = ∑ n ∈ Finset.Icc s.m N, s.seq n := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hns; simp only [Finset.mem_Icc] at hn hns
        exact s.vanish n (by omega)
    have ht_eq : ∑ n ∈ Finset.Icc (min s.m t.m) N, t.seq n = ∑ n ∈ Finset.Icc t.m N, t.seq n := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hnt; simp only [Finset.mem_Icc] at hn hnt
        exact t.vanish n (by omega)
    rw [hs_eq, ht_eq]
  exact Filter.Tendsto.congr (fun N ↦ (hpartial N).symm) (Filter.Tendsto.sub hs ht)

theorem Series.sub {s t:Series} (hs: s.converges) (ht: t.converges) :
    (s - t).converges ∧ (s-t).sum = s.sum - t.sum := by
  -- [Exercise solution]
  have h := (convergesTo_sum hs).sub (convergesTo_sum ht)
  exact ⟨converges_of_convergesTo h, sum_of_converges h⟩

abbrev Series.from (s:Series) (m₁:ℤ) : Series := mk' (m := max s.m m₁) (fun n ↦ s.seq (n:ℤ))

/-- Proposition 7.2.14 (c) (Series laws) / Exercise 7.2.5 -/
theorem Series.converges_from (s:Series) (k:ℕ) : s.converges ↔ (s.from (s.m+k)).converges := by
  -- [Exercise solution]
  set C := ∑ n ∈ Finset.Ico s.m (s.m + k), s.seq n
  have hsplit : ∀ N ≥ s.m + (k : ℤ), s.partial N = C + (s.from (s.m + k)).partial N := by
    intro N hN
    unfold Series.partial
    have hm : (s.from (s.m + k)).m = s.m + k := max_eq_right (by omega)
    have h_union : Finset.Ico s.m (s.m + k) ∪ Finset.Icc (s.m + k) N = Finset.Icc s.m N := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have h_disj : Disjoint (Finset.Ico s.m (s.m + k)) (Finset.Icc (s.m + k) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
      omega
    rw [← h_union, Finset.sum_union h_disj]
    congr 1
    rw [hm]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    symm
    exact Series.eval_mk' _ (by omega)
  constructor
  · intro ⟨L, hL⟩
    use L - C
    have hev : (fun N ↦ s.partial N - C) =ᶠ[Filter.atTop] (s.from (s.m + k)).partial := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici (s.m + k), Filter.Ici_mem_atTop _, ?_⟩
      intro N hN
      dsimp
      rw [hsplit N hN]
      ring
    exact Filter.Tendsto.congr' hev (Filter.Tendsto.sub hL tendsto_const_nhds)
  · intro ⟨L, hL⟩
    use C + L
    have hev : (fun N ↦ C + (s.from (s.m + k)).partial N) =ᶠ[Filter.atTop] s.partial := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici (s.m + k), Filter.Ici_mem_atTop _, ?_⟩
      intro N hN
      exact (hsplit N hN).symm
    exact Filter.Tendsto.congr' hev (Filter.Tendsto.add tendsto_const_nhds hL)

theorem Series.sum_from {s:Series} (k:ℕ) (h: s.converges) :
    s.sum = ∑ n ∈ Finset.Ico s.m (s.m+k), s.seq n + (s.from (s.m+k)).sum := by
  -- [Exercise solution]
  have h' : (s.from (s.m + k)).converges := (converges_from s k).mp h
  have h1 := convergesTo_sum h
  have h2 := convergesTo_sum h'
  set C := ∑ n ∈ Finset.Ico s.m (s.m + k), s.seq n
  have hsplit : ∀ N ≥ s.m + (k : ℤ), s.partial N = C + (s.from (s.m + k)).partial N := by
    intro N hN
    unfold Series.partial
    have hm : (s.from (s.m + k)).m = s.m + k := max_eq_right (by omega)
    have h_union : Finset.Ico s.m (s.m + k) ∪ Finset.Icc (s.m + k) N = Finset.Icc s.m N := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have h_disj : Disjoint (Finset.Ico s.m (s.m + k)) (Finset.Icc (s.m + k) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
      omega
    rw [← h_union, Finset.sum_union h_disj]
    congr 1
    rw [hm]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    symm
    exact Series.eval_mk' _ (by omega)
  have hev : (fun N ↦ C + (s.from (s.m + k)).partial N) =ᶠ[Filter.atTop] s.partial := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici (s.m + k), Filter.Ici_mem_atTop _, ?_⟩
    intro N hN
    exact (hsplit N hN).symm
  have h1' : Filter.atTop.Tendsto s.partial (nhds (C + (s.from (s.m + k)).sum)) :=
    Filter.Tendsto.congr' hev (Filter.Tendsto.add tendsto_const_nhds h2)
  exact tendsto_nhds_unique h1 h1'

/-- Proposition 7.2.14 (d) (Series laws) / Exercise 7.2.5 -/
theorem Series.shift {s:Series} {x:ℝ} (h: s.convergesTo x) (L:ℤ) :
    (mk' (m := s.m + L) (fun n ↦ s.seq (n - L))).convergesTo x := by
  -- [Exercise solution]
  set t := mk' (m := s.m + L) (fun n ↦ s.seq (n - L))
  have hpartial : ∀ N : ℤ, t.partial N = s.partial (N - L) := by
    intro N
    unfold Series.partial
    change ∑ n ∈ Finset.Icc (s.m + L) N, t.seq n = ∑ n ∈ Finset.Icc s.m (N - L), s.seq n
    apply Finset.sum_bij (fun n _ ↦ n - L)
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ heq
      omega
    · intro m' hm'
      simp only [Finset.mem_Icc] at hm'
      refine ⟨m' + L, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      exact Series.eval_mk' _ hn.1
  have htend : Filter.atTop.Tendsto (fun N : ℤ ↦ N - L) Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + L, fun a ha ↦ by omega⟩
  exact Filter.Tendsto.congr (fun N ↦ (hpartial N).symm) (h.comp htend)

/-- Lemma 7.2.15 (telescoping series) / Exercise 7.2.6 -/
theorem Series.telescope {a:ℕ → ℝ} (ha: Filter.atTop.Tendsto a (nhds 0)) :
    ((fun n:ℕ ↦ a n - a (n+1)):Series).convergesTo (a 0) := by
  -- [Exercise solution]
  set s : Series := ((fun n:ℕ ↦ a n - a (n+1)) : Series)
  have hpartial : ∀ k : ℕ, s.partial (k : ℤ) = a 0 - a (k + 1) := by
    intro k
    induction k with
    | zero =>
      unfold Series.partial
      simp [s]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl]
      rw [Series.partial_succ _ (by change (k : ℤ) ≥ 0 - 1; omega), ih]
      have hseq : s.seq ((k + 1 : ℕ) : ℤ) = a (k + 1) - a (k + 2) := by
        simpa [s] using Series.eval_coe (fun n:ℕ ↦ a n - a (n+1)) (k + 1)
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, hseq]
      ring
  have hev : (fun N : ℤ ↦ a 0 - a (N.toNat + 1)) =ᶠ[Filter.atTop] s.partial := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici (0 : ℤ), Filter.Ici_mem_atTop _, ?_⟩
    intro N hN
    have hN0 : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
    calc a 0 - a (N.toNat + 1) = s.partial (N.toNat : ℤ) := (hpartial N.toNat).symm
      _ = s.partial N := by rw [hN0]
  have htend : Filter.atTop.Tendsto (fun N : ℤ ↦ N.toNat + 1) Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨(b : ℤ), fun N hN ↦ by omega⟩
  have hlim : Filter.atTop.Tendsto (fun N : ℤ ↦ a 0 - a (N.toNat + 1)) (nhds (a 0)) := by
    simpa using tendsto_const_nhds.sub (ha.comp htend)
  exact Filter.Tendsto.congr' hev hlim

/-- Exercise 7.2.1 -/
def Series.exercise_7_2_1_convergent :
  Decidable ( (mk' (m := 1) (fun n ↦ (-1:ℝ)^(n:ℤ))).converges ) := by
  -- [Exercise solution]
  -- The first line of this proof should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, Series.eval_mk' _ (le_max_right N 1), abs_neg_one_zpow] at h1
  norm_num at h1


end Chapter7
