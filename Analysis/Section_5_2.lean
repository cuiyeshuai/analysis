import Mathlib.Tactic
import Analysis.Section_5_1


/-!
# Analysis I, Section 5.2: Equivalent Cauchy sequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Notion of an ε-close and eventually ε-close sequences of rationals.
- Notion of an equivalent Cauchy sequence of rationals.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/


abbrev Rat.CloseSeq (ε: ℚ) (a b: Chapter5.Sequence) : Prop :=
  ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n)

abbrev Rat.EventuallyClose (ε: ℚ) (a b: Chapter5.Sequence) : Prop :=
  ∃ N, ε.CloseSeq (a.from N) (b.from N)

namespace Chapter5

/-- Definition 5.2.1 ($ε$-close sequences) -/
lemma Rat.closeSeq_def (ε: ℚ) (a b: Sequence) :
    ε.CloseSeq a b ↔ ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n) := by rfl

/-- Example 5.2.2 (a) -/
example : (0.1:ℚ).CloseSeq ((fun n:ℕ ↦ ((-1)^n:ℚ)):Sequence)
    ((fun n:ℕ ↦ ((1.1:ℚ) * (-1)^n)):Sequence) := by
  -- [Exercise solution]
  rw [Rat.closeSeq_def]
  intro n hn _
  simp only [Sequence.n0_coe] at hn
  lift n to ℕ using hn
  simp [Rat.Close]
  have h : (-1:ℚ)^n - (1.1:ℚ) * (-1)^n = (-0.1) * (-1)^n := by ring
  rw [h, abs_mul, abs_pow]
  norm_num

/-- Example 5.2.2 (b) -/
example : ¬ (0.1:ℚ).Steady ((fun n:ℕ ↦ ((-1)^n:ℚ)):Sequence) := by
  -- [Exercise solution]
  rw [Rat.Steady.coe]
  by_contra h
  specialize h 0 1
  simp [Rat.Close] at h
  norm_num at h

/-- Example 5.2.2 (c) -/
example : ¬ (0.1:ℚ).Steady ((fun n:ℕ ↦ ((1.1:ℚ) * (-1)^n)):Sequence) := by
  -- [Exercise solution]
  rw [Rat.Steady.coe]
  by_contra h
  specialize h 0 1
  simp [Rat.Close] at h
  norm_num at h

/-- Definition 5.2.3 (Eventually ε-close sequences) -/
lemma Rat.eventuallyClose_def (ε: ℚ) (a b: Sequence) :
    ε.EventuallyClose a b ↔ ∃ N, ε.CloseSeq (a.from N) (b.from N) := by rfl

/-- Definition 5.2.3 (Eventually ε-close sequences) -/
lemma Rat.eventuallyClose_iff (ε: ℚ) (a b: ℕ → ℚ) :
    ε.EventuallyClose (a:Sequence) (b:Sequence) ↔ ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  -- [Exercise solution]
  rw [Rat.eventuallyClose_def]
  constructor
  · rintro ⟨N, hN⟩
    use N.toNat
    intro n hn
    have hn' : (n : ℤ) ≥ ((a:Sequence).from N).n₀ := by simp; omega
    have hn'' : (n : ℤ) ≥ ((b:Sequence).from N).n₀ := by simp; omega
    have hclose := hN n hn' hn''
    have hle : (n : ℤ) ≥ N := by omega
    rw [Sequence.from_eval _ hle, Sequence.from_eval _ hle] at hclose
    simpa [Rat.Close] using hclose
  · rintro ⟨N, hN⟩
    use (N : ℤ)
    intro n hn _
    simp at hn
    lift n to ℕ using (by omega)
    have hle : (n : ℤ) ≥ (N : ℤ) := by omega
    rw [Rat.Close, Sequence.from_eval _ hle, Sequence.from_eval _ hle]
    simp only [Sequence.eval_coe]
    exact hN n (by omega)

/-- Example 5.2.5 -/
example : ¬ (0.1:ℚ).CloseSeq ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  -- [Exercise solution]
  by_contra h
  specialize h 0 (by simp) (by simp)
  simp [Rat.Close] at h
  norm_num at h

example : (0.1:ℚ).EventuallyClose ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  -- [Exercise solution]
  rw [Rat.eventuallyClose_iff]
  use 1
  intro n hn
  calc |((1:ℚ) + 10^(-(n:ℤ)-1)) - ((1:ℚ) - 10^(-(n:ℤ)-1))|
    _ = 2 * (10:ℚ)^(-(n:ℤ)-1) := by
        rw [show ((1:ℚ) + 10^(-(n:ℤ)-1)) - ((1:ℚ) - 10^(-(n:ℤ)-1)) = 2 * 10^(-(n:ℤ)-1) by ring]
        exact abs_of_nonneg (by positivity)
    _ ≤ 2 * (10:ℚ)^(-2:ℤ) := by
        gcongr
        · norm_num
        · omega
    _ ≤ 0.1 := by norm_num

example : (0.01:ℚ).EventuallyClose ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  -- [Exercise solution]
  rw [Rat.eventuallyClose_iff]
  use 2
  intro n hn
  calc |((1:ℚ) + 10^(-(n:ℤ)-1)) - ((1:ℚ) - 10^(-(n:ℤ)-1))|
    _ = 2 * (10:ℚ)^(-(n:ℤ)-1) := by
        rw [show ((1:ℚ) + 10^(-(n:ℤ)-1)) - ((1:ℚ) - 10^(-(n:ℤ)-1)) = 2 * 10^(-(n:ℤ)-1) by ring]
        exact abs_of_nonneg (by positivity)
    _ ≤ 2 * (10:ℚ)^(-3:ℤ) := by
        gcongr
        · norm_num
        · omega
    _ ≤ 0.01 := by norm_num

/-- Definition 5.2.6 (Equivalent sequences) -/
abbrev Sequence.Equiv (a b: ℕ → ℚ) : Prop :=
  ∀ ε > (0:ℚ), ε.EventuallyClose (a:Sequence) (b:Sequence)

/-- Definition 5.2.6 (Equivalent sequences) -/
lemma Sequence.equiv_def (a b: ℕ → ℚ) :
    Equiv a b ↔ ∀ (ε:ℚ), ε > 0 → ε.EventuallyClose (a:Sequence) (b:Sequence) := by rfl

/-- Definition 5.2.6 (Equivalent sequences) -/
lemma Sequence.equiv_iff (a b: ℕ → ℚ) : Equiv a b ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  -- [Exercise solution]
  rw [Sequence.equiv_def]
  constructor <;> intro h ε hε
  · exact (Rat.eventuallyClose_iff ε a b).mp (h ε hε)
  · exact (Rat.eventuallyClose_iff ε a b).mpr (h ε hε)

/-- Proposition 5.2.8 -/
lemma Sequence.equiv_example :
  -- This proof is perhaps more complicated than it needs to be; a shorter version may be
  -- possible that is still faithful to the original text.
  Equiv (fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)) (fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)) := by
  set a := fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)
  set b := fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)
  rw [equiv_iff]
  intro ε hε
  have hab (n:ℕ) : |a n - b n| = 2 * 10 ^ (-(n:ℤ)-1) := calc
    _ = |((1:ℚ) + (10:ℚ)^(-(n:ℤ)-1)) - ((1:ℚ) - (10:ℚ)^(-(n:ℤ)-1))| := rfl
    _ = |2 * (10:ℚ)^(-(n:ℤ)-1)| := by ring_nf
    _ = _ := abs_of_nonneg (by positivity)
  have hab' (N:ℕ) : ∀ n ≥ N, |a n - b n| ≤ 2 * 10 ^(-(N:ℤ)-1) := by
    intro n hn; rw [hab n]; gcongr; norm_num
  have hN : ∃ N:ℕ, 2 * (10:ℚ) ^(-(N:ℤ)-1) ≤ ε := by
    have hN' (N:ℕ) : 2 * (10:ℚ)^(-(N:ℤ)-1) ≤ 2/(N+1) := calc
      _ = 2 / (10:ℚ)^(N+1) := by
        field_simp
        simp [←Section_4_3.pow_eq_zpow, ←zpow_add₀ (show 10 ≠ (0:ℚ) by norm_num)]
      _ ≤ _ := by
        gcongr
        apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ (2:ℚ) by norm_num)
          (show (2:ℚ) ≤ 10 by norm_num) _)
        convert Nat.cast_le.mpr (Section_4_3.two_pow_geq (N+1)) using 1 <;> try infer_instance
        all_goals simp
    choose N hN using exists_nat_gt (2 / ε)
    refine ⟨ N, (hN' N).trans ?_ ⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    grind [mul_comm]
  choose N hN using hN; use N; intro n hn
  linarith [hab' N n hn]

/-- Exercise 5.2.1 -/
theorem Sequence.isCauchy_of_equiv {a b: ℕ → ℚ} (hab: Equiv a b) :
    (a:Sequence).IsCauchy ↔ (b:Sequence).IsCauchy := by
  -- [Exercise solution]
  have imp : ∀ {x y : ℕ → ℚ}, Equiv x y → (x:Sequence).IsCauchy → (y:Sequence).IsCauchy := by
    intro x y hxy hx
    rw [Sequence.IsCauchy.coe] at hx ⊢
    rw [Sequence.equiv_iff] at hxy
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hx (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hxy (ε / 3) (by positivity)
    use max N₁ N₂
    intro j hj k hk
    have hj₁ : j ≥ N₁ := le_trans (le_max_left N₁ N₂) hj
    have hk₁ : k ≥ N₁ := le_trans (le_max_left N₁ N₂) hk
    have hj₂ : j ≥ N₂ := le_trans (le_max_right N₁ N₂) hj
    have hk₂ : k ≥ N₂ := le_trans (le_max_right N₁ N₂) hk
    have hxj := hN₂ j hj₂
    have hxk := hN₂ k hk₂
    have hjk := hN₁ j hj₁ k hk₁
    rw [Section_4_3.dist_eq] at hjk ⊢
    calc |y j - y k|
      _ = |(y j - x j) + ((x j - x k) + (x k - y k))| := by ring_nf
      _ ≤ |y j - x j| + |(x j - x k) + (x k - y k)| := abs_add_le _ _
      _ ≤ |y j - x j| + (|x j - x k| + |x k - y k|) := by gcongr; exact abs_add_le _ _
      _ = |x j - y j| + |x j - x k| + |x k - y k| := by rw [abs_sub_comm (y j) (x j)]; ring
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hba : Equiv b a := by
    rw [Sequence.equiv_iff] at hab ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hab ε hε
    use N
    intro n hn
    rw [abs_sub_comm]
    exact hN n hn
  constructor
  · exact imp hab
  · exact imp hba

/-- Exercise 5.2.2 -/
theorem Sequence.isBounded_of_eventuallyClose {ε:ℚ} {a b: ℕ → ℚ} (hab: ε.EventuallyClose a b) :
    (a:Sequence).IsBounded ↔ (b:Sequence).IsBounded := by
  -- [Exercise solution]
  have imp : ∀ {x y : ℕ → ℚ}, ε.EventuallyClose x y →
      (x:Sequence).IsBounded → (y:Sequence).IsBounded := by
    intro x y hxy hx
    rw [Rat.eventuallyClose_iff] at hxy
    obtain ⟨N, hN⟩ := hxy
    obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := hx
    obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := IsBounded.finite (fun i : Fin N ↦ y i)
    refine ⟨max (M₁ + ε) M₂, le_trans hM₂_nonneg (le_max_right _ _), ?_⟩
    intro n
    by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0
      simp only [Sequence.eval_coe]
      by_cases hnN : n < N
      · exact le_trans (hM₂ ⟨n, hnN⟩) (le_max_right _ _)
      · have hn_ge : n ≥ N := by omega
        have h1 : |x n - y n| ≤ ε := hN n hn_ge
        have h2 : |x n| ≤ M₁ := by simpa using hM₁ (n : ℤ)
        calc |y n|
          _ = |(y n - x n) + x n| := by ring_nf
          _ ≤ |y n - x n| + |x n| := abs_add_le _ _
          _ = |x n - y n| + |x n| := by rw [abs_sub_comm]
          _ ≤ ε + M₁ := add_le_add h1 h2
          _ = M₁ + ε := by ring
          _ ≤ max (M₁ + ε) M₂ := le_max_left _ _
    · have hzero : (y:Sequence) n = 0 := (y:Sequence).vanish n (by simp; omega)
      rw [hzero, abs_zero]
      exact le_trans hM₂_nonneg (le_max_right _ _)
  have hba : ε.EventuallyClose b a := by
    rw [Rat.eventuallyClose_iff] at hab ⊢
    obtain ⟨N, hN⟩ := hab
    use N
    intro n hn
    rw [abs_sub_comm]
    exact hN n hn
  constructor
  · exact imp hab
  · exact imp hba

end Chapter5
