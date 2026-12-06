import Mathlib.Tactic
import Analysis.Section_6_5

/-!
# Analysis I, Section 6.6: Subsequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of a subsequence.
-/

namespace Chapter6

/-- Definition 6.6.1 -/
abbrev Sequence.subseq (a b: ℕ → ℝ) : Prop := ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, b n = a (f n)

/-- Example 6.6.2 -/
example (a:ℕ → ℝ) : Sequence.subseq a (fun n ↦ a (2 * n)) := by
  -- [Exercise solution]
  refine ⟨fun n ↦ 2 * n, ?_, ?_⟩
  · intro m n hmn
    dsimp
    omega
  · intro n
    rfl

example {f: ℕ → ℕ} (hf: StrictMono f) : Function.Injective f := by
  -- [Exercise solution]
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have := hf hlt
    omega
  · rfl
  · have := hf hgt
    omega

example :
    Sequence.subseq (fun n ↦ if Even n then 1 + (10:ℝ)^(-(n/2:ℤ)-1) else (10:ℝ)^(-(n/2:ℤ)-1))
    (fun n ↦ 1 + (10:ℝ)^(-(n:ℤ)-1)) := by
  -- [Exercise solution]
  refine ⟨fun n ↦ 2 * n, ?_, ?_⟩
  · intro m n hmn
    dsimp
    omega
  · intro n
    have heven : Even (2 * n) := even_two_mul n
    simp [heven]

example :
    Sequence.subseq (fun n ↦ if Even n then 1 + (10:ℝ)^(-(n/2:ℤ)-1) else (10:ℝ)^(-(n/2:ℤ)-1))
    (fun n ↦ (10:ℝ)^(-(n:ℤ)-1)) := by
  -- [Exercise solution]
  refine ⟨fun n ↦ 2 * n + 1, ?_, ?_⟩
  · intro m n hmn
    dsimp
    omega
  · intro n
    have hodd : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    dsimp
    simp only [hodd, ↓reduceIte]
    congr 2
    omega

/-- Lemma 6.6.4 (reflexivity) / Exercise 6.6.1 -/
theorem Sequence.subseq_self (a:ℕ → ℝ) : Sequence.subseq a a := by
  -- [Exercise solution]
  refine ⟨fun n ↦ n, ?_, ?_⟩
  · intro m n hmn
    exact hmn
  · intro n
    rfl

/-- Lemma 6.6.4 (transitivity) / Exercise 6.6.1 -/
theorem Sequence.subseq_trans {a b c:ℕ → ℝ} (hab: Sequence.subseq a b) (hbc: Sequence.subseq b c) :
    Sequence.subseq a c := by
  -- [Exercise solution]
  obtain ⟨f, hf, hbf⟩ := hab
  obtain ⟨g, hg, hcg⟩ := hbc
  refine ⟨fun n ↦ f (g n), ?_, ?_⟩
  · intro m n hmn
    exact hf (hg hmn)
  · intro n
    rw [hcg n, hbf (g n)]

/-- Proposition 6.6.5 / Exercise 6.6.4 -/
theorem Sequence.convergent_iff_subseq (a:ℕ → ℝ) (L:ℝ) :
    (a:Sequence).TendsTo L ↔ ∀ b:ℕ → ℝ, Sequence.subseq a b → (b:Sequence).TendsTo L := by
  -- [Exercise solution]
  constructor
  · intro ha b ⟨f, hf, hbf⟩
    have hf_le : ∀ n : ℕ, n ≤ f n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        have hlt := hf (Nat.lt_add_one n)
        omega
    rw [tendsTo_iff] at ha ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    use max N 0
    intro n hn
    have hn0 : 0 ≤ n := le_trans (le_max_right _ _) hn
    lift n to ℕ using hn0
    have hn_ge : (n : ℤ) ≥ N := le_trans (le_max_left _ _) hn
    have hfk_ge : (f n : ℤ) ≥ N := by
      have : n ≤ f n := hf_le n
      omega
    have h := hN (f n : ℤ) hfk_ge
    rw [Sequence.eval_coe] at h ⊢
    rw [hbf n]
    exact h
  · intro h
    exact h a (subseq_self a)

/-- Proposition 6.6.6 / Exercise 6.6.5 -/
theorem Sequence.limit_point_iff_subseq (a:ℕ → ℝ) (L:ℝ) :
    (a:Sequence).LimitPoint L ↔ ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence).TendsTo L := by
  -- [Exercise solution]
  constructor
  · intro ha
    rw [limit_point_def] at ha
    have hex : ∀ (k M : ℕ), ∃ m ≥ M, |a m - L| ≤ 1 / ((k : ℝ) + 1) := by
      intro k M
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hnM, hn⟩ := ha (1 / ((k : ℝ) + 1)) hk (M : ℤ) (by simp)
      have hn0 : 0 ≤ n := by omega
      lift n to ℕ using hn0
      rw [Sequence.eval_coe] at hn
      exact ⟨n, by omega, hn⟩
    let f : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0)) (fun k prev ↦ Classical.choose (hex (k + 1) (prev + 1)))
    have hf_mono : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro k
      have hspec := Classical.choose_spec (hex (k + 1) (f k + 1))
      have : f (k + 1) = Classical.choose (hex (k + 1) (f k + 1)) := rfl
      omega
    have hf_bound : ∀ k : ℕ, |a (f k) - L| ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hex 0 0)).2
      | succ k => exact (Classical.choose_spec (hex (k + 1) (f k + 1))).2
    refine ⟨fun n ↦ a (f n), ⟨f, hf_mono, fun _ ↦ rfl⟩, ?_⟩
    rw [tendsTo_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    use (K : ℤ)
    intro n hn
    have hn0 : 0 ≤ n := by omega
    lift n to ℕ using hn0
    rw [Sequence.eval_coe]
    have hKn : K ≤ n := by omega
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hKn 1
    exact le_trans (hf_bound n) (le_trans hinv (le_of_lt hK))
  · rintro ⟨b, ⟨f, hf, hbf⟩, hb⟩
    have hf_le : ∀ n : ℕ, n ≤ f n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        have hlt := hf (Nat.lt_add_one n)
        omega
    rw [limit_point_def]
    rw [tendsTo_iff] at hb
    intro ε hε N hN
    obtain ⟨M, hM⟩ := hb ε hε
    have hN0 : 0 ≤ N := by simp at hN; exact hN
    let k : ℕ := max M.toNat N.toNat
    have hkM : (k : ℤ) ≥ M := by omega
    have hkN : (f k : ℤ) ≥ N := by
      have : k ≤ f k := hf_le k
      omega
    refine ⟨(f k : ℤ), hkN, ?_⟩
    have h := hM (k : ℤ) hkM
    rw [Sequence.eval_coe] at h ⊢
    rw [← hbf k]
    exact h

/-- Theorem 6.6.8 (Bolzano-Weierstrass theorem) -/
theorem Sequence.convergent_of_subseq_of_bounded {a:ℕ→ ℝ} (ha: (a:Sequence).IsBounded) :
    ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence).Convergent := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ ⟨ L_plus, hL_plus ⟩, ⟨ _, _ ⟩ ⟩ := finite_limsup_liminf_of_bounded ha
  have := limit_point_of_limsup hL_plus
  rw [limit_point_iff_subseq] at this; peel 2 this; solve_by_elim

/-- Exercise 6.6.2 -/
def Sequence.exist_subseq_of_subseq :
  Decidable (∃ a b : ℕ → ℝ, a ≠ b ∧ Sequence.subseq a b ∧ Sequence.subseq b a) := by
    -- The first line of this construction should be `apply isTrue` or `apply isFalse`.
    -- [Exercise solution]
    apply isTrue
    let a : ℕ → ℝ := fun n ↦ if Even n then 0 else 1
    let b : ℕ → ℝ := fun n ↦ a (n + 1)
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro h
      have h0 : a 0 = b 0 := congrFun h 0
      simp [a, b] at h0
    · refine ⟨fun n ↦ n + 1, ?_, ?_⟩
      · intro m n hmn
        dsimp
        omega
      · intro n
        rfl
    · refine ⟨fun n ↦ n + 1, ?_, ?_⟩
      · intro m n hmn
        dsimp
        omega
      · intro n
        dsimp [a, b]
        have heven : Even (n + 1 + 1) ↔ Even n := by simp [Nat.even_add]
        simp [heven]

/--
  Exercise 6.6.3.  You may find the API around Mathlib's {name}`Nat.find` to be useful
  (and {syntax command}`open Classical` to avoid any decidability issues)
-/
theorem Sequence.subseq_of_unbounded {a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded) :
    ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence)⁻¹.TendsTo 0 := by
  -- [Exercise solution]
  open Classical in
  have hex : ∀ (k M : ℕ), ∃ m : ℕ, m ≥ M ∧ |a m| ≥ (k : ℝ) + 1 := by
    intro k M
    by_contra hcon
    push Not at hcon
    apply ha
    let B : ℝ := max ((k : ℝ) + 1) (∑ i ∈ Finset.range M, |a i|)
    refine ⟨B, by positivity, ?_⟩
    intro n
    by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0
      rw [Sequence.eval_coe]
      by_cases hnM : n < M
      · have hle : |a n| ≤ ∑ i ∈ Finset.range M, |a i| :=
          Finset.single_le_sum (fun i _ ↦ abs_nonneg (a i)) (Finset.mem_range.mpr hnM)
        exact le_trans hle (le_max_right _ _)
      · exact le_trans (le_of_lt (hcon n (by omega))) (le_max_left _ _)
    · rw [(a : Sequence).vanish n (by simp; omega), abs_zero]
      positivity
  let f : ℕ → ℕ := Nat.rec (Nat.find (hex 0 0)) (fun k prev ↦ Nat.find (hex (k + 1) (prev + 1)))
  have hf_mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hspec := Nat.find_spec (hex (k + 1) (f k + 1))
    have : f (k + 1) = Nat.find (hex (k + 1) (f k + 1)) := rfl
    omega
  have hf_bound : ∀ k : ℕ, |a (f k)| ≥ (k : ℝ) + 1 := by
    intro k
    cases k with
    | zero => exact (Nat.find_spec (hex 0 0)).2
    | succ k =>
      exact (Nat.find_spec (hex (k + 1) (f k + 1))).2
  refine ⟨fun n ↦ a (f n), ⟨f, hf_mono, fun _ ↦ rfl⟩, ?_⟩
  rw [tendsTo_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  use (K : ℤ)
  intro n hn
  have hn0 : 0 ≤ n := by omega
  lift n to ℕ using hn0
  have hKn : K ≤ n := by omega
  rw [Sequence.inv_eval, Sequence.eval_coe, sub_zero, abs_inv]
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hge : (K : ℝ) + 1 ≤ |a (f n)| := by
    have hKnR : (K : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hKn 1
    exact le_trans hKnR (hf_bound n)
  have hinv_le : (|a (f n)|)⁻¹ ≤ 1 / ((K : ℝ) + 1) := by
    rw [one_div]
    exact inv_anti₀ hpos hge
  exact le_trans hinv_le (le_of_lt hK)


end Chapter6
