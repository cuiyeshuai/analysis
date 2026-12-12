import Mathlib.Tactic
import Analysis.Section_5_4


/-!
# Analysis I, Section 5.5: The least upper bound property

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Upper bound and least upper bound on the real line

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

open scoped Pointwise

/-- Definition 5.5.1 (upper bounds). Here we use the {name}`upperBounds` set defined in Mathlib. -/
theorem Real.upperBound_def (E: Set Real) (M: Real) : M ∈ upperBounds E ↔ ∀ x ∈ E, x ≤ M :=
  mem_upperBounds

theorem Real.lowerBound_def (E: Set Real) (M: Real) : M ∈ lowerBounds E ↔ ∀ x ∈ E, x ≥ M :=
  mem_lowerBounds

/-- API for Example 5.5.2 -/
theorem Real.Icc_def (x y:Real) : .Icc x y = { z | x ≤ z ∧ z ≤ y } := rfl

/-- API for Example 5.5.2 -/
theorem Real.mem_Icc (x y z:Real) : z ∈ Set.Icc x y ↔ x ≤ z ∧ z ≤ y := by simp [Real.Icc_def]

/-- Example 5.5.2 -/
example (M: Real) : M ∈ upperBounds (.Icc 0 1) ↔ M ≥ 1 := by
  -- [Exercise solution]
  rw [Real.upperBound_def]
  constructor
  · intro h
    apply h
    rw [Real.mem_Icc]
    exact ⟨zero_le_one, le_refl 1⟩
  · intro h x hx
    rw [Real.mem_Icc] at hx
    exact hx.2.trans h

/-- API for Example 5.5.3 -/
theorem Real.Ioi_def (x:Real) : .Ioi x = { z | z > x } := rfl

/-- Example 5.5.3 -/
example : ¬ ∃ M : Real, M ∈ upperBounds (.Ioi 0) := by
  -- [Exercise solution]
  rintro ⟨M, hM⟩
  rw [Real.upperBound_def] at hM
  set x := max M 0 + 1
  have hx : x ∈ Set.Ioi (0 : Real) := by
    rw [Real.Ioi_def]
    simp only [Set.mem_ofPred_eq]
    have h0 : (0 : Real) ≤ max M 0 := le_max_right M 0
    linarith
  have hle : x ≤ M := hM x hx
  have hMle : M ≤ max M 0 := le_max_left M 0
  linarith

/-- Example 5.5.4 -/
example : ∀ M, M ∈ upperBounds (∅ : Set Real) := by
  -- [Exercise solution]
  intro M
  rw [Real.upperBound_def]
  intro x hx
  simp at hx

theorem Real.upperBound_upper {M M': Real} (h: M ≤ M') {E: Set Real} (hb: M ∈ upperBounds E) :
    M' ∈ upperBounds E := by
  -- [Exercise solution]
  rw [upperBound_def] at hb ⊢
  intro x hx
  exact (hb x hx).trans h

/-- Definition 5.5.5 (least upper bound).  Here we use the {name}`IsLUB` predicate defined in Mathlib. -/
theorem Real.isLUB_def (E: Set Real) (M: Real) :
    IsLUB E M ↔ M ∈ upperBounds E ∧ ∀ M' ∈ upperBounds E, M' ≥ M := by rfl

theorem Real.isGLB_def (E: Set Real) (M: Real) :
    IsGLB E M ↔ M ∈ lowerBounds E ∧ ∀ M' ∈ lowerBounds E, M' ≤ M := by rfl

/-- Example 5.5.6 -/
example : IsLUB (.Icc 0 1) (1 : Real) := by
  -- [Exercise solution]
  rw [Real.isLUB_def]
  constructor
  · rw [Real.upperBound_def]
    intro x hx
    rw [Real.mem_Icc] at hx
    exact hx.2
  · intro M' hM'
    rw [Real.upperBound_def] at hM'
    apply hM'
    rw [Real.mem_Icc]
    exact ⟨zero_le_one, le_refl 1⟩

/-- Example 5.5.7 -/
example : ¬∃ M, IsLUB (∅: Set Real) M := by
  -- [Exercise solution]
  rintro ⟨M, hM⟩
  rw [Real.isLUB_def] at hM
  have hM1 : M - 1 ∈ upperBounds (∅ : Set Real) := by
    rw [Real.upperBound_def]
    intro x hx
    simp at hx
  have hle : M ≤ M - 1 := hM.2 (M - 1) hM1
  linarith

/-- Proposition 5.5.8 (Uniqueness of least upper bound). -/
theorem Real.LUB_unique {E: Set Real} {M M': Real} (h1: IsLUB E M) (h2: IsLUB E M') : M = M' := by
  grind [Real.isLUB_def]

/-- Definition of "bounded above", using Mathlib notation -/
theorem Real.bddAbove_def (E: Set Real) : BddAbove E ↔ ∃ M, M ∈ upperBounds E := Set.nonempty_def

theorem Real.bddBelow_def (E: Set Real) : BddBelow E ↔ ∃ M, M ∈ lowerBounds E := Set.nonempty_def

/-- Exercise 5.5.2 -/
theorem Real.upperBound_between {E: Set Real} {n:ℕ} {L K:ℤ} (hLK: L < K)
  (hK: K*((1/(n+1):ℚ):Real) ∈ upperBounds E) (hL: L*((1/(n+1):ℚ):Real) ∉ upperBounds E) :
    ∃ m, L < m
    ∧ m ≤ K
    ∧ m*((1/(n+1):ℚ):Real) ∈ upperBounds E
    ∧ (m-1)*((1/(n+1):ℚ):Real) ∉ upperBounds E := by
  -- [Exercise solution]
  have h_discrete : ∀ (P : ℤ → Prop) (L' K' : ℤ), L' < K' → P K' → ¬ P L' →
      ∃ m, L' < m ∧ m ≤ K' ∧ P m ∧ ¬ P (m - 1) := by
    intro P L' K' hLK' hPK' hPL'
    have hclaim : ∀ k : ℕ, 1 ≤ k → P (L' + k) →
        ∃ m, L' < m ∧ m ≤ L' + k ∧ P m ∧ ¬ P (m - 1) := by
      intro k hk hPk
      induction k, hk using Nat.le_induction with
      | base =>
        refine ⟨L' + 1, by omega, by omega, hPk, ?_⟩
        simpa using hPL'
      | succ k hk ih =>
        by_cases hP_prev : P (L' + k)
        · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih hP_prev
          exact ⟨m, hm1, by omega, hm3, hm4⟩
        · refine ⟨L' + (k + 1 : ℕ), by omega, by omega, hPk, ?_⟩
          have heq : L' + ((k + 1 : ℕ) : ℤ) - 1 = L' + (k : ℤ) := by omega
          rwa [heq]
    have hKL : L' + ((K' - L').toNat : ℤ) = K' := by omega
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hclaim (K' - L').toNat (by omega) (by rwa [hKL])
    exact ⟨m, hm1, by omega, hm3, hm4⟩
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
    h_discrete (fun m : ℤ ↦ (m : Real) * ((1/(n+1):ℚ):Real) ∈ upperBounds E) L K hLK hK hL
  refine ⟨m, hm1, hm2, hm3, ?_⟩
  have hm_sub : (m : Real) - 1 = ((m - 1 : ℤ) : Real) := by
    change ((m : ℚ) : Real) - ((1 : ℚ) : Real) = (((m - 1 : ℤ) : ℚ) : Real)
    rw [Real.ratCast_sub]
    congr 1
    push_cast
    ring
  rwa [hm_sub]

/-- Exercise 5.5.3 -/
theorem Real.upperBound_discrete_unique {E: Set Real} {n:ℕ} {m m':ℤ}
  (hm1: (((m:ℚ) / (n+1):ℚ):Real) ∈ upperBounds E)
  (hm2: (((m:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∉ upperBounds E)
  (hm'1: (((m':ℚ) / (n+1):ℚ):Real) ∈ upperBounds E)
  (hm'2: (((m':ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∉ upperBounds E) :
    m = m' := by
  -- [Exercise solution]
  have aux : ∀ {a b : ℤ}, a < b →
      (((a:ℚ) / (n+1):ℚ):Real) ∈ upperBounds E →
      (((b:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∉ upperBounds E → False := by
    intro a b hab ha hb
    have hq_le : (a : ℚ) / (n + 1) ≤ (b : ℚ) / (n + 1) - 1 / (n + 1) := by
      have hab' : (a : ℚ) ≤ (b : ℚ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hab
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hab' hpos.le
    have hr_le : (((a:ℚ) / (n+1):ℚ):Real) ≤ (((b:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) := by
      rw [Real.le_iff]
      obtain hlt | heq := lt_or_eq_of_le hq_le
      · left; exact (Real.lt_of_coe _ _).mp hlt
      · right; rw [heq]
    exact hb (Real.upperBound_upper hr_le ha)
  obtain hlt | rfl | hgt := lt_trichotomy m m'
  · exact False.elim (aux hlt hm1 hm'2)
  · rfl
  · exact False.elim (aux hgt hm'1 hm2)

/-- Lemmas that can be helpful for proving 5.5.4 -/
theorem Sequence.IsCauchy.abs {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy):
  ((|a| : ℕ → ℚ) : Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  use N
  intro j hj k hk
  have h := hN j hj k hk
  simp only [Section_4_3.dist_eq, Pi.abs_apply] at h ⊢
  exact (abs_abs_sub_abs_le (a j) (a k)).trans h

theorem Real.LIM.abs_eq {a b:ℕ → ℚ} (ha: (a: Sequence).IsCauchy)
    (hb: (b: Sequence).IsCauchy) (h: LIM a = LIM b): LIM |a| = LIM |b| := by
  -- [Exercise solution]
  rw [Real.LIM_eq_LIM (Sequence.IsCauchy.abs ha) (Sequence.IsCauchy.abs hb), Sequence.equiv_iff]
  rw [Real.LIM_eq_LIM ha hb, Sequence.equiv_iff] at h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  use N
  intro n hn
  simp only [Pi.abs_apply]
  exact (abs_abs_sub_abs_le (a n) (b n)).trans (hN n hn)

theorem Real.LIM.abs_eq_pos {a: ℕ → ℚ} (h: LIM a > 0) (ha: (a:Sequence).IsCauchy):
    LIM a = LIM |a| := by
  -- [Exercise solution]
  rw [← Real.isPos_iff, Real.isPos_def] at h
  obtain ⟨b, ⟨c, hc, hb_pos⟩, hb_cauchy, h_eq⟩ := h
  have habs_b : |b| = b := by
    ext n
    simp only [Pi.abs_apply]
    exact _root_.abs_of_pos (lt_of_lt_of_le hc (hb_pos n))
  have h_abs_eq := Real.LIM.abs_eq ha hb_cauchy h_eq
  rw [h_abs_eq, habs_b, ← h_eq]

theorem Real.LIM_abs {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy): |LIM a| = LIM |a| := by
  -- [Exercise solution]
  obtain hgt | hlt | heq := Real.trichotomous' (LIM a) 0
  · rw [_root_.abs_of_pos hgt]
    exact Real.LIM.abs_eq_pos hgt ha
  · rw [_root_.abs_of_neg hlt, Real.neg_LIM a ha]
    have hneg_pos : LIM (-a) > 0 := by
      rw [← Real.neg_LIM a ha]
      linarith
    have heq1 := Real.LIM.abs_eq_pos hneg_pos (Sequence.IsCauchy.neg a ha)
    have habs_neg : |-a| = |a| := by
      ext n
      simp only [Pi.abs_apply, Pi.neg_apply, abs_neg]
    rwa [habs_neg] at heq1
  · rw [heq, abs_zero]
    have h0 : LIM a = LIM (fun _ ↦ (0:ℚ)) := by rw [heq, Real.LIM.zero]
    have h_abs := Real.LIM.abs_eq ha (Sequence.IsCauchy.const 0) h0
    have habs0 : |(fun _ : ℕ ↦ (0:ℚ))| = (fun _ : ℕ ↦ (0:ℚ)) := by
      ext n
      simp
    rw [h_abs, habs0, Real.LIM.zero]

theorem Real.LIM_of_le' {x:Real} {a:ℕ → ℚ} (hcauchy: (a:Sequence).IsCauchy)
    (h: ∃ N, ∀ n ≥ N, a n ≤ x) : LIM a ≤ x := by
  -- [Exercise solution]
  obtain ⟨N, hN⟩ := h
  set b : ℕ → ℚ := fun n ↦ if n < N then a N else a n
  have hab : Sequence.Equiv a b := by
    rw [Sequence.equiv_iff]
    intro ε hε
    use N
    intro n hn
    have hnot : ¬ (n < N) := by omega
    simp [b, hnot, hε.le]
  have hb_cauchy : (b:Sequence).IsCauchy := (Sequence.isCauchy_of_equiv hab).mp hcauchy
  have hlim_eq : LIM a = LIM b := (Real.LIM_eq_LIM hcauchy hb_cauchy).mpr hab
  have hb_le : ∀ n, (b n : Real) ≤ x := by
    intro n
    by_cases hn : n < N
    · simp only [b, hn, ↓reduceIte]
      exact hN N (le_refl N)
    · simp only [b, hn, ↓reduceIte]
      exact hN n (by omega)
  rw [hlim_eq]
  exact Real.LIM_of_le hb_cauchy hb_le

/-- Exercise 5.5.4 -/
theorem Real.LIM_of_Cauchy {q:ℕ → ℚ} (hq: ∀ M, ∀ n ≥ M, ∀ n' ≥ M, |q n - q n'| ≤ 1 / (M+1)) :
    (q:Sequence).IsCauchy ∧ ∀ M, |q M - LIM q| ≤ 1 / (M+1) := by
  -- [Exercise solution]
  have hq_cauchy : (q:Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    use M
    intro j hj k hk
    rw [Section_4_3.dist_eq]
    have h1 := hq M j hj k hk
    have h2 : (1 : ℚ) / ((M : ℚ) + 1) ≤ ε := by
      have hM_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
      rw [div_le_iff₀ hM_pos]
      rw [div_lt_iff₀ hε] at hM
      nlinarith
    exact h1.trans h2
  refine ⟨hq_cauchy, ?_⟩
  intro M
  set a : ℕ → ℚ := fun n ↦ q M - q n
  have ha_cauchy : (a:Sequence).IsCauchy :=
    Sequence.IsCauchy.sub (Sequence.IsCauchy.const (q M)) hq_cauchy
  have hlim_a : LIM a = (q M : Real) - LIM q := by
    rw [Real.ratCast_def (q M), Real.LIM_sub (Sequence.IsCauchy.const (q M)) hq_cauchy]
    rfl
  rw [← hlim_a, Real.LIM_abs ha_cauchy]
  apply Real.LIM_of_le' (Sequence.IsCauchy.abs ha_cauchy)
  use M
  intro n hn
  simp only [Pi.abs_apply, a]
  have hle_q : |q M - q n| ≤ (1 : ℚ) / ((M : ℚ) + 1) := hq M M (le_refl M) n hn
  have hle_r : ((|q M - q n| : ℚ) : Real) ≤ (((1 : ℚ) / ((M : ℚ) + 1) : ℚ) : Real) := by
    rw [Real.le_iff]
    obtain hlt | heq := lt_or_eq_of_le hle_q
    · left; exact (Real.lt_of_coe _ _).mp hlt
    · right; rw [heq]
  have hr_eq : (((1 : ℚ) / ((M : ℚ) + 1) : ℚ) : Real) = 1 / ((M : Real) + 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.ratCast_mul, ← Real.inv_ratCast, ← Real.ratCast_add]
    rfl
  rwa [hr_eq] at hle_r

/--
The sequence m₁, m₂, … is well-defined.
This proof uses a different indexing convention than the text
-/
lemma Real.LUB_claim1 (n : ℕ) {E: Set Real} (hE: Set.Nonempty E) (hbound: BddAbove E)
:  ∃! m:ℤ,
      (((m:ℚ) / (n+1):ℚ):Real) ∈ upperBounds E
      ∧ ¬ (((m:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∈ upperBounds E := by
  set x₀ := Set.Nonempty.some hE
  observe hx₀ : x₀ ∈ E
  set ε := ((1/(n+1):ℚ):Real)
  have hpos : ε.IsPos := by simp [isPos_iff, ε]; positivity
  apply existsUnique_of_exists_of_unique
  . rw [bddAbove_def] at hbound; obtain ⟨ M, hbound ⟩ := hbound
    obtain ⟨K, _, hK⟩ := le_mul hpos M
    obtain ⟨L', _, hL⟩ := le_mul hpos (-x₀)
    set L := -(L':ℤ)
    have claim1_1 : L * ε < x₀ := by simp [L]; linarith
    have claim1_2 : L * ε ∉ upperBounds E := by grind [upperBound_def]
    have claim1_3 : (K:Real) > (L:Real) := by
      contrapose! claim1_2
      replace claim1_2 := mul_le_mul_left claim1_2 hpos
      simp_rw [mul_comm] at claim1_2
      replace claim1_2 : M ≤ L * ε := by order
      grind [upperBound_upper]
    have claim1_4 : ∃ m:ℤ, L < m ∧ m ≤ K ∧ m*ε ∈ upperBounds E ∧ (m-1)*ε ∉ upperBounds E := by
      convert Real.upperBound_between (n := n) _ _ claim1_2
      . qify; rwa [←gt_iff_lt, gt_of_coe]
      simp [ε] at *; apply upperBound_upper _ hbound; order
    obtain ⟨m, _, _, hm, hm'⟩ := claim1_4; use m
    have : (m/(n+1):ℚ) = m*ε := by simp [ε]; field_simp
    exact ⟨ by convert hm, by convert hm'; simp [this, sub_mul, ε] ⟩
  grind [upperBound_discrete_unique]

lemma Real.LUB_claim2 {E : Set Real} (N:ℕ) {a b: ℕ → ℚ}
  (hb : ∀ n, b n = 1 / (↑n + 1))
  (hm1 : ∀ (n : ℕ), ↑(a n) ∈ upperBounds E)
  (hm2 : ∀ (n : ℕ), ↑((a - b) n) ∉ upperBounds E)
: ∀ n ≥ N, ∀ n' ≥ N, |a n - a n'| ≤ 1 / (N+1) := by
    intro n hn n' hn'
    rw [abs_le]
    constructor
    . specialize hm1 n; specialize hm2 n'
      have bound1 : ((a-b) n') < a n := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
      have bound3 : 1/((n':ℚ)+1) ≤ 1/(N+1) := by gcongr
      rw [←neg_le_neg_iff] at bound3; rw [Pi.sub_apply] at bound1; grind
    specialize hm1 n'; specialize hm2 n
    have bound1 : ((a-b) n) < a n' := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
    have bound2 : ((a-b) n) = a n - 1 / (n+1) := by simp [hb n]
    have bound3 : 1/((n+1):ℚ) ≤ 1/(N+1) := by gcongr
    linarith

/-- Theorem 5.5.9 (Existence of least upper bound). -/
theorem Real.LUB_exist {E: Set Real} (hE: Set.Nonempty E) (hbound: BddAbove E): ∃ S, IsLUB E S := by
  -- This proof is written to follow the structure of the original text.
  set x₀ := hE.some
  have hx₀ : x₀ ∈ E := hE.some_mem
  set m : ℕ → ℤ := fun n ↦ (LUB_claim1 n hE hbound).exists.choose
  set a : ℕ → ℚ := fun n ↦ (m n:ℚ) / (n+1)
  set b : ℕ → ℚ := fun n ↦ 1 / (n+1)
  have claim1 (n: ℕ) := LUB_claim1 n hE hbound
  have hb : (b:Sequence).IsCauchy := .harmonic'
  have hm1 (n:ℕ) := (claim1 n).exists.choose_spec.1
  have hm2 (n:ℕ) : ¬((a - b) n: Real) ∈ upperBounds E := (claim1 n).exists.choose_spec.2
  have claim2 (N:ℕ) := LUB_claim2 N (by aesop) hm1 hm2
  have claim3 : (a:Sequence).IsCauchy := (LIM_of_Cauchy claim2).1
  set S := LIM a; use S
  have claim4 : S = LIM (a - b) := by
    have : LIM b = 0 := LIM.harmonic
    simp [←LIM_sub claim3 hb, S, this]
  rw [isLUB_def, upperBound_def]
  constructor
  . intro x hx; apply LIM_of_ge claim3; intro n
    exact (upperBound_def E (a n)).mp (hm1 n) x hx
  intro y hy
  have claim5 (n:ℕ) : y ≥ (a-b) n := by contrapose! hm2; use n; apply upperBound_upper _ hy; order
  rw [claim4]; apply LIM_of_le _ claim5; solve_by_elim [Sequence.IsCauchy.sub]

/-- A bare-bones extended real class to define supremum. -/
inductive ExtendedReal where
| neg_infty : ExtendedReal
| real (x:Real) : ExtendedReal
| infty : ExtendedReal

/-- Mathlib prefers {syntax term}`⊤` to denote the +∞ element. -/
instance ExtendedReal.inst_Top : Top ExtendedReal where
  top := infty

/-- Mathlib prefers {syntax term}`⊥` to denote the -∞ element. -/
instance ExtendedReal.inst_Bot: Bot ExtendedReal where
  bot := neg_infty

instance ExtendedReal.coe_real : Coe Real ExtendedReal where
  coe x := ExtendedReal.real x

instance ExtendedReal.real_coe : Coe ExtendedReal Real where
  coe X := match X with
  | neg_infty => 0
  | real x => x
  | infty => 0

abbrev ExtendedReal.IsFinite (X : ExtendedReal) : Prop := match X with
  | neg_infty => False
  | real _ => True
  | infty => False

theorem ExtendedReal.finite_eq_coe {X: ExtendedReal} (hX: X.IsFinite) :
    X = ((X:Real):ExtendedReal) := by
  cases X <;> try simp [IsFinite] at hX
  simp

open Classical in
/-- Definition 5.5.10 (Supremum). -/
noncomputable abbrev ExtendedReal.sup (E: Set Real) : ExtendedReal :=
  if h1:E.Nonempty then (if h2:BddAbove E then ((Real.LUB_exist h1 h2).choose:Real) else ⊤) else ⊥

/-- Definition 5.5.10 (Supremum of empty set). -/
theorem ExtendedReal.sup_of_empty : sup ∅ = ⊥ := by simp [sup]

/-- Definition 5.5.10 (Supremum of unbounded set). -/
theorem ExtendedReal.sup_of_unbounded {E: Set Real} (hb: ¬ BddAbove E) : sup E = ⊤ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [sup, hE, hb]

/-- Definition 5.5.10 (Supremum of bounded set). -/
theorem ExtendedReal.sup_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    IsLUB E (sup E) := by
  simp [hnon, hb, sup]; exact (Real.LUB_exist hnon hb).choose_spec

theorem ExtendedReal.sup_of_bounded_finite {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    (sup E).IsFinite := by simp [sup, hnon, hb, IsFinite]

/-- Proposition 5.5.12 -/
theorem Real.exist_sqrt_two : ∃ x:Real, x^2 = 2 := by
  -- This proof is written to follow the structure of the original text.
  set E := { y:Real | y ≥ 0 ∧ y^2 < 2 }
  have claim1: 2 ∈ upperBounds E := by
    rw [upperBound_def]
    intro y hy; simp [E] at hy; contrapose! hy
    intro hpos
    calc
      _ ≤ 2 * 2 := by norm_num
      _ ≤ y * y := by gcongr
      _ = y^2 := by ring
  have claim1' : BddAbove E := by rw [bddAbove_def]; use 2
  have claim2: 1 ∈ E := by simp [E]
  observe claim2': E.Nonempty
  set x := ((ExtendedReal.sup E):Real)
  have claim3 : IsLUB E x := by grind [ExtendedReal.sup_of_bounded]
  have claim4 : x ≥ 1 := by grind [isLUB_def, upperBound_def]
  have claim5 : x ≤ 2 := by grind [isLUB_def]
  have claim6 : x.IsPos := by rw [isPos_iff]; linarith
  use x; obtain h | h | h := trichotomous' (x^2) 2
  . have claim11: ∃ ε, 0 < ε ∧ ε < 1 ∧ x^2 - 4*ε > 2 := by
      set ε := min (1/2) ((x^2-2)/8)
      have hx : x^2 - 2 > 0 := by linarith
      have hε : 0 < ε := by positivity
      observe hε1: ε ≤ 1/2
      observe hε2: ε ≤ (x^2-2)/8
      refine' ⟨ ε, hε, _, _ ⟩ <;> linarith
    obtain ⟨ε, hε1, hε2, hε3⟩ := claim11
    have claim12: (x-ε)^2 > 2 := calc
      _ = x^2 - 2 * ε * x + ε * ε := by ring
      _ ≥ x^2 - 2 * ε * 2 + 0 * 0 := by gcongr
      _ = x^2 - 4 * ε := by ring
      _ > 2 := hε3
    have why (y:Real) (hy: y ∈ E) : x - ε ≥ y := by
      -- [Exercise solution]
      simp only [E, Set.mem_ofPred_eq] at hy
      by_contra! hlt
      have hpos_xe : 0 ≤ x - ε := by linarith
      have hsq : (x - ε)^2 < y^2 := by
        rw [sq, sq]
        nlinarith
      linarith
    have claim13: x-ε ∈ upperBounds E := by rwa [upperBound_def]
    have claim14: x ≤ x-ε := by grind [isLUB_def]
    linarith
  . have claim7 : ∃ ε, 0 < ε ∧ ε < 1 ∧ x^2 + 5*ε < 2 := by
      set ε := min (1/2) ((2-x^2)/10)
      have hx : 2 - x^2 > 0 := by linarith
      have hε: 0 < ε := by positivity
      have hε1: ε ≤ 1/2 := min_le_left _ _
      have hε2: ε ≤ (2 - x^2)/10 := min_le_right _ _
      refine ⟨ ε, hε, ?_, ?_ ⟩ <;> linarith
    obtain ⟨ε, hε1, hε2, hε3⟩ := claim7
    have claim8 : (x+ε)^2 < 2 := calc
      _ = x^2 + (2*x)*ε + ε*ε := by ring
      _ ≤ x^2 + (2*2)*ε + 1*ε := by gcongr
      _ = x^2 + 5*ε := by ring
      _ < 2 := hε3
    have claim9 : x + ε ∈ E := by simp [E, claim8]; linarith
    have claim10 : x + ε ≤ x := by grind [isLUB_def, upperBound_def]
    linarith
  assumption

/-- Remark 5.5.13 -/
theorem Real.exist_irrational : ∃ x:Real, ¬ ∃ q:ℚ, x = (q:Real) := by
  -- [Exercise solution]
  obtain ⟨x, hx⟩ := Real.exist_sqrt_two
  refine ⟨x, ?_⟩
  rintro ⟨q, rfl⟩
  have hq2 : (q^2 : ℚ) = 2 := by
    rw [← Real.ratCast_inj, sq, ← Real.ratCast_mul, ← sq]
    exact hx
  have hnd : (q.num.natAbs)^2 = 2 * q.den^2 := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
      rw [Rat.mul_den_eq_num]
    have hq_sq : (q.num : ℚ)^2 = 2 * (q.den : ℚ)^2 := by
      calc (q.num : ℚ)^2 = (q * (q.den : ℚ))^2 := by rw [hq_eq]
      _ = q^2 * (q.den : ℚ)^2 := by ring
      _ = 2 * (q.den : ℚ)^2 := by rw [hq2]
    have h_int : (q.num : ℤ)^2 = 2 * (q.den : ℤ)^2 := by exact_mod_cast hq_sq
    have h_abs : (q.num.natAbs : ℤ)^2 = (q.num : ℤ)^2 := Int.natAbs_sq q.num
    rw [← h_abs] at h_int
    exact_mod_cast h_int
  have h2_dvd_num : 2 ∣ q.num.natAbs := by
    apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
    exact ⟨q.den^2, hnd⟩
  have ⟨k, hk⟩ := h2_dvd_num
  have hnd2 : 2 * k^2 = q.den^2 := by
    rw [hk] at hnd
    linarith
  have h2_dvd_den : 2 ∣ q.den := by
    apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
    exact ⟨k^2, hnd2.symm⟩
  have hcop := q.reduced
  have h2_dvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_dvd_num h2_dvd_den
  rw [hcop] at h2_dvd_gcd
  norm_num at h2_dvd_gcd

/-- Helper lemma for Exercise 5.5.1. -/
theorem Real.mem_neg (E: Set Real) (x:Real) : x ∈ -E ↔ -x ∈ E := Set.mem_neg

/-- Exercise 5.5.1 -/
theorem Real.inf_neg {E: Set Real} {M:Real} (h: IsLUB E M) : IsGLB (-E) (-M) := by
  -- [Exercise solution]
  rw [isLUB_def, upperBound_def] at h
  rw [isGLB_def, lowerBound_def]
  constructor
  · intro x hx
    rw [mem_neg] at hx
    have hle := h.1 (-x) hx
    linarith
  · intro M' hM'
    rw [lowerBound_def] at hM'
    have h_ub : -M' ∈ upperBounds E := by
      rw [upperBound_def]
      intro y hy
      have hy_neg : -y ∈ -E := by
        rw [mem_neg, neg_neg]
        exact hy
      have hge := hM' (-y) hy_neg
      linarith
    have hge := h.2 (-M') h_ub
    linarith

theorem Real.GLB_exist {E: Set Real} (hE: Set.Nonempty E) (hbound: BddBelow E): ∃ S, IsGLB E S := by
  -- [Exercise solution]
  have hnegE : Set.Nonempty (-E) := by
    obtain ⟨x, hx⟩ := hE
    exact ⟨-x, by rwa [mem_neg, neg_neg]⟩
  have hneg_bound : BddAbove (-E) := by
    rw [bddBelow_def] at hbound
    obtain ⟨m, hm⟩ := hbound
    rw [lowerBound_def] at hm
    rw [bddAbove_def]
    refine ⟨-m, ?_⟩
    rw [upperBound_def]
    intro y hy
    rw [mem_neg] at hy
    have hge := hm (-y) hy
    linarith
  obtain ⟨S, hS⟩ := Real.LUB_exist hnegE hneg_bound
  refine ⟨-S, ?_⟩
  have hglb := Real.inf_neg hS
  rwa [neg_neg] at hglb

open Classical in
noncomputable abbrev ExtendedReal.inf (E: Set Real) : ExtendedReal :=
  if h1:E.Nonempty then (if h2:BddBelow E then ((Real.GLB_exist h1 h2).choose:Real) else ⊥) else ⊤

theorem ExtendedReal.inf_of_empty : inf ∅ = ⊤ := by simp [inf]

theorem ExtendedReal.inf_of_unbounded {E: Set Real} (hb: ¬ BddBelow E) : inf E = ⊥ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [inf, hE, hb]

theorem ExtendedReal.inf_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddBelow E) :
    IsGLB E (inf E) := by simp [hnon, hb, inf]; exact (Real.GLB_exist hnon hb).choose_spec

theorem ExtendedReal.inf_of_bounded_finite {E: Set Real} (hnon: E.Nonempty) (hb: BddBelow E) :
    (inf E).IsFinite := by simp [inf, hnon, hb, IsFinite]

/-- Exercise 5.5.5 -/
theorem Real.irrat_between {x y:Real} (hxy: x < y) :
    ∃ z, x < z ∧ z < y ∧ ¬ ∃ q:ℚ, z = (q:Real) := by
  -- [Exercise solution]
  obtain ⟨α, hα⟩ := Real.exist_irrational
  have hlt : x - α < y - α := by linarith
  obtain ⟨r, hr1, hr2⟩ := Real.rat_between hlt
  refine ⟨α + (r : Real), by linarith, by linarith, ?_⟩
  rintro ⟨q, hq⟩
  apply hα
  refine ⟨q - r, ?_⟩
  rw [← Real.ratCast_sub]
  linarith

/- Use the notion of supremum in this section to define a Mathlib `sSup` operation -/
noncomputable instance Real.inst_SupSet : SupSet Real where
  sSup E := ((ExtendedReal.sup E):Real)

/-- Use the {name}`sSup` operation to build a conditionally complete lattice structure on {name}`Real`. -/
noncomputable instance Real.inst_conditionallyCompleteLattice :
    ConditionallyCompleteLattice Real :=
  conditionallyCompleteLatticeOfLatticeOfsSup Real
  (by intros; solve_by_elim [ExtendedReal.sup_of_bounded])

theorem ExtendedReal.sSup_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    IsLUB E (sSup E) := sup_of_bounded hnon hb

end Chapter5
