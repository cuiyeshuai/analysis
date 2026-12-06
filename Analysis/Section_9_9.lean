import Mathlib.Tactic
import Analysis.Section_6_1
import Mathlib.Data.Nat.Nth
import Analysis.Section_9_6
/-!
# Analysis I, Section 9.9: Uniform continuity

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- API for Mathlib's {name}`UniformContinuousOn`.
- Continuous functions on compact intervals are uniformly continuous.

-/

open Chapter6 Filter

namespace Chapter9

example : ContinuousOn (fun x:ℝ ↦ 1/x) (.Ioo 0 2) := by
  -- [Exercise solution]
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro x ⟨hx, _⟩
  exact ne_of_gt hx

example : ¬ BddOn (fun x:ℝ ↦ 1/x) (.Ioo 0 2) := by
  -- [Exercise solution]
  intro ⟨M, hM⟩
  set N := max M 1 + 1
  have hN1 : 1 < N := by linarith [le_max_right M 1]
  have hx0 : 0 < 1 / N := by positivity
  have hx2 : 1 / N < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hbound := hM (1 / N) ⟨hx0, hx2⟩
  have hval : |1 / (1 / N)| = N := by
    rw [one_div_one_div, abs_of_pos (by positivity)]
  rw [hval] at hbound
  linarith [le_max_left M 1]

/-- Example 9.9.1 -/
example (x : ℝ) :
  let f : ℝ → ℝ := fun x ↦ 1/x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 1
  let δ : ℝ := 1/11
  |x-x₀| ≤ δ → |f x - f x₀| ≤ ε := by
  extract_lets f ε x₀ δ
  -- [Exercise solution]
  intro hx
  dsimp [f, ε, x₀, δ] at *
  have hx_bounds := abs_le.mp hx
  have hx_ge : (10 : ℝ) / 11 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hdiff : 1 / x - 1 / 1 = (1 - x) / x := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hx_pos, abs_sub_comm, div_le_iff₀ hx_pos]
  nlinarith

example (x:ℝ) :
  let f : ℝ → ℝ := fun x ↦ 1/x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 0.1
  let δ : ℝ := 1/1010
  |x-x₀| ≤ δ → |f x - f x₀| ≤ ε := by
  extract_lets -merge f ε x₀ δ -- need the `-merge` flag due to the collision of `ε` and `x₀`
  -- [Exercise solution]
  intro hx
  dsimp [f, ε, x₀, δ] at *
  have hx_bounds := abs_le.mp hx
  have hx_ge : (100 : ℝ) / 1010 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hden_pos : 0 < 0.1 * x := by positivity
  have hdiff : 1 / x - 1 / 0.1 = (0.1 - x) / (0.1 * x) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos, abs_sub_comm, div_le_iff₀ hden_pos]
  nlinarith

example (x:ℝ) :
  let g : ℝ → ℝ := fun x ↦ 2*x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 1
  let δ : ℝ := 0.05
  |x-x₀| ≤ δ → |g x - g x₀| ≤ ε := by
  extract_lets g ε x₀ δ
  -- [Exercise solution]
  intro hx
  dsimp [g, ε, x₀, δ] at *
  rw [show 2 * x - 2 * 1 = 2 * (x - 1) by ring, abs_mul, abs_of_pos (by norm_num)]
  linarith

example (x₀ x : ℝ) :
  let g : ℝ → ℝ := fun x ↦ 2*x
  let ε : ℝ := 0.1
  let δ : ℝ := 0.05
  |x-x₀| ≤ δ → |g x - g x₀| ≤ ε := by
  extract_lets g ε δ
  -- [Exercise solution]
  intro hx
  dsimp [g, ε, δ] at *
  rw [show 2 * x - 2 * x₀ = 2 * (x - x₀) by ring, abs_mul, abs_of_pos (by norm_num)]
  linarith

/-- Definition 9.9.2.  Here we use the Mathlib term {name}`UniformContinuousOn` -/
theorem UniformContinuousOn.iff (f: ℝ → ℝ) (X:Set ℝ) : UniformContinuousOn f X  ↔
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x₀ ∈ X, ∀ x ∈ X, δ.Close x x₀ → ε.Close (f x) (f x₀) := by
  simp_rw [Metric.uniformContinuousOn_iff_le, Real.Close]
  grind

theorem ContinuousOn.ofUniformContinuousOn {X:Set ℝ} (f: ℝ → ℝ) (hf: UniformContinuousOn f X) :
  ContinuousOn f X := by
  -- [Exercise solution]
  rw [ContinuousOn.eq_1]
  intro x₀ hx₀
  rw [ContinuousWithinAt.iff]
  intro ε hε
  rw [UniformContinuousOn.iff] at hf
  obtain ⟨δ, hδ, hclose⟩ := hf (ε / 2) (half_pos hε)
  use δ, hδ
  intro x ⟨hxX, hx_ball⟩
  have hdx : δ.Close x x₀ := by
    rw [Real.Close, Real.dist_eq, abs_le]
    simp only [Set.mem_Ioo] at hx_ball
    constructor <;> linarith
  have hfx := hclose x₀ hx₀ x hxX hdx
  rw [Real.Close, Real.dist_eq] at hfx
  linarith

example : ¬ UniformContinuousOn (fun x:ℝ ↦ 1/x) (Set.Ioo 0 2) := by
  -- [Exercise solution]
  rw [UniformContinuousOn.iff]
  push Not
  use 1, by norm_num
  intro δ hδ
  set x₀ : ℝ := min (1 / 2) (δ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (by positivity)
  have hx₀_lt2 : x₀ < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hx₀_le_δ : x₀ ≤ δ / 2 := min_le_right _ _
  set x : ℝ := x₀ / 2
  have hx_pos : 0 < x := by positivity
  have hx_lt2 : x < 2 := by dsimp [x]; linarith
  refine ⟨x₀, ⟨hx₀_pos, hx₀_lt2⟩, x, ⟨hx_pos, hx_lt2⟩, ?_, ?_⟩
  · rw [Real.Close, Real.dist_eq, show x - x₀ = -(x₀ / 2) by dsimp [x]; ring,
      abs_neg, abs_of_pos (by positivity)]
    linarith
  · rw [Real.dist_eq]
    have hdiff : 1 / x - 1 / x₀ = 1 / x₀ := by
      dsimp [x]
      field_simp
      ring
    rw [hdiff, abs_of_pos (by positivity)]
    have hx₀_le_half : x₀ ≤ 1 / 2 := min_le_left _ _
    rw [lt_one_div (by norm_num) hx₀_pos]
    linarith

end Chapter9

/--
Definition 9.9.5.  This is similar but not identical to {name}`Real.CloseSeq` from
Section 6.1.
-/
abbrev Real.CloseSeqs (ε:ℝ) (a b: Chapter6.Sequence) : Prop :=
  (a.m = b.m) ∧ ∀ n ≥ a.m, ε.Close (a n) (b n)

abbrev Real.EventuallyCloseSeqs (ε:ℝ) (a b: Chapter6.Sequence) : Prop :=
  ∃ N ≥ a.m, ε.CloseSeqs (a.from N) (b.from N)

abbrev Chapter6.Sequence.equiv (a b: Sequence) : Prop :=
  ∀ ε > (0:ℝ), ε.EventuallyCloseSeqs a b

/-- Remark 9.9.6 -/
theorem Chapter6.Sequence.equiv_iff_rat (a b: Sequence) :
  a.equiv b ↔ ∀ ε > (0:ℚ), (ε:ℝ).EventuallyCloseSeqs a b := by
  -- [Exercise solution]
  constructor
  · intro h ε hε
    exact h (ε : ℝ) (by exact_mod_cast hε)
  · intro h ε hε
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
    have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
    obtain ⟨N, hN, hm, hclose⟩ := h q hq_rat
    refine ⟨N, hN, hm, ?_⟩
    intro n hn
    have hn_close := hclose n hn
    rw [Real.Close] at hn_close ⊢
    linarith

/-- Lemma 9.9.7 / Exercise 9.9.1 -/
theorem Chapter6.Sequence.equiv_iff (a b: Sequence) :
  a.equiv b ↔ atTop.Tendsto (fun n ↦ a n - b n) (nhds 0) := by
  -- [Exercise solution]
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN, hm, hclose⟩ := h (ε / 2) (half_pos hε)
    use max a.m N
    intro n hn
    have hn_from : n ≥ (a.from N).m := by
      dsimp [Sequence.from]
      exact hn
    have hcn := hclose n hn_from
    have hn_N : n ≥ N := le_trans (le_max_right _ _) hn
    rw [Real.Close, Sequence.from_eval a hn_N, Sequence.from_eval b hn_N] at hcn
    rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
    linarith
  · intro h ε hε
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max N (max a.m b.m), le_trans (le_max_left _ _) (le_max_right _ _), ?_, ?_⟩
    · dsimp [Sequence.from]
      omega
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_ge : n ≥ max N (max a.m b.m) := by omega
      have hn_N : n ≥ N := le_trans (le_max_left _ _) hn_ge
      rw [Real.Close, Sequence.from_eval a hn_ge, Sequence.from_eval b hn_ge]
      have hdist := hN n hn_N
      rw [Real.dist_eq, sub_zero, ← Real.dist_eq] at hdist
      exact le_of_lt hdist


namespace Chapter9


/-- Proposition 9.9.8 / Exercise 9.9.2 -/
theorem UniformContinuousOn.iff_preserves_equiv {X:Set ℝ} (f: ℝ → ℝ) :
  UniformContinuousOn f X ↔
  ∀ x y: ℕ → ℝ, (∀ n, x n ∈ X) → (∀ n, y n ∈ X) →
  (x:Sequence).equiv (y:Sequence) →
  (f ∘ x:Sequence).equiv (f ∘ y:Sequence) := by
  -- [Exercise solution]
  constructor
  · intro hf x y hx hy hequiv ε hε
    rw [UniformContinuousOn.iff] at hf
    obtain ⟨δ, hδ, hdelta⟩ := hf ε hε
    obtain ⟨N, hN, _, hclose⟩ := hequiv δ hδ
    have hN0 : 0 ≤ N := hN
    refine ⟨N, hN0, ?_, ?_⟩
    · dsimp [Sequence.from]
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_N : n ≥ N := by omega
      have hn_0 : 0 ≤ n := by omega
      lift n to ℕ using hn_0
      have hxn : ((x : Sequence).from N) n = x n := by
        rw [Sequence.from_eval _ hn_N, Sequence.eval_coe]
      have hyn : ((y : Sequence).from N) n = y n := by
        rw [Sequence.from_eval _ hn_N, Sequence.eval_coe]
      have hfxn : ((f ∘ x : Sequence).from N) n = f (x n) := by
        rw [Sequence.from_eval _ hn_N, Sequence.eval_coe, Function.comp_apply]
      have hfyn : ((f ∘ y : Sequence).from N) n = f (y n) := by
        rw [Sequence.from_eval _ hn_N, Sequence.eval_coe, Function.comp_apply]
      have hn_from_x : (n : ℤ) ≥ ((x : Sequence).from N).m := by
        dsimp [Sequence.from]
        omega
      have hc := hclose n hn_from_x
      rw [hxn, hyn] at hc
      rw [hfxn, hfyn]
      exact hdelta (y n) (hy n) (x n) (hx n) hc
  · intro h
    rw [UniformContinuousOn.iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfail⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x₀ ∈ X, ∃ x ∈ X,
        ((1 : ℝ) / ((n : ℝ) + 1)).Close x x₀ ∧ ε < dist (f x) (f x₀) := by
      intro n
      exact hfail (1 / ((n : ℝ) + 1)) (by positivity)
    choose x₀ hx₀ x hx hclose hfar using hseq
    have hequiv : (x : Sequence).equiv (x₀ : Sequence) := by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨(N : ℤ), by simp, ?_, ?_⟩
      · dsimp [Sequence.from]
      · intro n hn
        dsimp [Sequence.from] at hn
        have hn_0 : 0 ≤ n := by omega
        have hn_N : n ≥ (N : ℤ) := by omega
        lift n to ℕ using hn_0
        have hnN : N ≤ n := by exact_mod_cast hn_N
        rw [Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N, Sequence.eval_coe, Sequence.eval_coe]
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have hc := hclose n
        rw [Real.Close] at hc ⊢
        linarith
    have hfequiv := h x x₀ hx hx₀ hequiv
    obtain ⟨N, hN, _, hfclose⟩ := hfequiv ε hε
    simp at hN
    lift N to ℕ using hN
    have hNm : (N : ℤ) ≥ ((f ∘ x : Sequence).from N).m := by
      dsimp [Sequence.from]
      omega
    have hcf := hfclose N hNm
    rw [Sequence.from_eval _ le_rfl, Sequence.from_eval _ le_rfl, Sequence.eval_coe, Sequence.eval_coe,
      Function.comp_apply, Function.comp_apply] at hcf
    rw [Real.Close] at hcf
    linarith [hfar N]

/-- Remark 9.9.9 -/
theorem Chapter6.Sequence.equiv_const (x₀: ℝ) (x:ℕ → ℝ) : atTop.Tendsto x (nhds x₀) ↔
  (x:Sequence).equiv (fun n:ℕ ↦ x₀:Sequence) := by
  -- [Exercise solution]
  constructor
  · intro h ε hε
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N : ℤ), by simp, ?_, ?_⟩
    · dsimp [Sequence.from]
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_0 : 0 ≤ n := by omega
      have hn_N : n ≥ (N : ℤ) := by omega
      lift n to ℕ using hn_0
      have hnN : N ≤ n := by exact_mod_cast hn_N
      rw [Real.Close, Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N,
        Sequence.eval_coe, Sequence.eval_coe]
      exact le_of_lt (hN n hnN)
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN, _, hclose⟩ := h (ε / 2) (half_pos hε)
    simp at hN
    lift N to ℕ using hN
    use N
    intro n hn
    have hn_Z : (n : ℤ) ≥ (N : ℤ) := by exact_mod_cast hn
    have hn_m : (n : ℤ) ≥ ((x : Sequence).from N).m := by
      dsimp [Sequence.from]
      omega
    have hc := hclose n hn_m
    rw [Real.Close, Sequence.from_eval _ hn_Z, Sequence.from_eval _ hn_Z,
      Sequence.eval_coe, Sequence.eval_coe] at hc
    linarith

/-- Example 9.9.10 -/
noncomputable abbrev f_9_9_10 : ℝ → ℝ := fun x ↦ 1/x

example : (fun n:ℕ ↦ 1/(n+1:ℝ):Sequence).equiv (fun n:ℕ ↦ 1/(2*(n+1):ℝ):Sequence) := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨(N : ℤ), by simp, ?_, ?_⟩
  · dsimp [Sequence.from]
  · intro n hn
    dsimp [Sequence.from] at hn
    have hn_0 : 0 ≤ n := by omega
    have hn_N : n ≥ (N : ℤ) := by omega
    lift n to ℕ using hn_0
    have hnN : N ≤ n := by exact_mod_cast hn_N
    rw [Real.Close, Real.dist_eq, Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N,
      Sequence.eval_coe, Sequence.eval_coe]
    have hdiff : 1 / ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [hdiff, abs_of_pos (by positivity)]
    have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith

example (n:ℕ) : 1/(n+1:ℝ) ∈ Set.Ioo 0 2 := by
  -- [Exercise solution]
  constructor
  · positivity
  · calc 1 / ((n : ℝ) + 1) ≤ 1 / 1 := by gcongr; linarith
    _ < 2 := by norm_num

example (n:ℕ) : 1/(2*(n+1):ℝ) ∈ Set.Ioo 0 2 := by
  -- [Exercise solution]
  constructor
  · positivity
  · calc 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by gcongr; linarith
    _ < 2 := by norm_num

example : ¬ (fun n:ℕ ↦ f_9_9_10 (1/(n+1:ℝ)):Sequence).equiv (fun n:ℕ ↦ f_9_9_10 (1/(2*(n+1):ℝ)):Sequence) := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hN, _, hclose⟩ := h (1 / 2) (by norm_num)
  simp at hN
  lift N to ℕ using hN
  have hNm : (N : ℤ) ≥ ((fun n:ℕ ↦ f_9_9_10 (1/(n+1:ℝ)):Sequence).from N).m := by
    dsimp [Sequence.from]
    omega
  have hc := hclose N hNm
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ le_rfl, Sequence.from_eval _ le_rfl,
    Sequence.eval_coe, Sequence.eval_coe] at hc
  dsimp [f_9_9_10] at hc
  rw [one_div_one_div, one_div_one_div, show ((N : ℝ) + 1) - 2 * ((N : ℝ) + 1) = -((N : ℝ) + 1) by ring,
    abs_neg, abs_of_pos (by positivity)] at hc
  linarith

example : ¬ UniformContinuousOn f_9_9_10 (.Ioo 0 2) := by
  -- [Exercise solution]
  rw [UniformContinuousOn.iff_preserves_equiv]
  push Not
  refine ⟨fun n ↦ 1 / (n + 1 : ℝ), fun n ↦ 1 / (2 * (n + 1 : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · positivity
    · calc 1 / ((n : ℝ) + 1) ≤ 1 / 1 := by gcongr; linarith
      _ < 2 := by norm_num
  · intro n
    constructor
    · positivity
    · calc 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by gcongr; linarith
      _ < 2 := by norm_num
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨(N : ℤ), by simp, ?_, ?_⟩
    · dsimp [Sequence.from]
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_0 : 0 ≤ n := by omega
      have hn_N : n ≥ (N : ℤ) := by omega
      lift n to ℕ using hn_0
      have hnN : N ≤ n := by exact_mod_cast hn_N
      rw [Real.Close, Real.dist_eq, Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N,
        Sequence.eval_coe, Sequence.eval_coe]
      have hdiff : 1 / ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff, abs_of_pos (by positivity)]
      have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith
  · intro h
    obtain ⟨N, hN, _, hclose⟩ := h (1 / 2) (by norm_num)
    simp at hN
    lift N to ℕ using hN
    have hNm : (N : ℤ) ≥ ((f_9_9_10 ∘ fun n:ℕ ↦ 1/(n+1:ℝ):Sequence).from N).m := by
      dsimp [Sequence.from]
      omega
    have hc := hclose N hNm
    rw [Real.Close, Real.dist_eq, Sequence.from_eval _ le_rfl, Sequence.from_eval _ le_rfl,
      Sequence.eval_coe, Sequence.eval_coe, Function.comp_apply, Function.comp_apply] at hc
    dsimp [f_9_9_10] at hc
    rw [one_div_one_div, one_div_one_div, show ((N : ℝ) + 1) - 2 * ((N : ℝ) + 1) = -((N : ℝ) + 1) by ring,
      abs_neg, abs_of_pos (by positivity)] at hc
    linarith

/-- Example 9.9.11 -/
abbrev f_9_9_11 : ℝ → ℝ := fun x ↦ x^2

example : ((fun n:ℕ ↦ (n+1:ℝ)):Sequence).equiv ((fun n:ℕ ↦ (n+1)+1/(n+1:ℝ)):Sequence) := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨(N : ℤ), by simp, ?_, ?_⟩
  · dsimp [Sequence.from]
  · intro n hn
    dsimp [Sequence.from] at hn
    have hn_0 : 0 ≤ n := by omega
    have hn_N : n ≥ (N : ℤ) := by omega
    lift n to ℕ using hn_0
    have hnN : N ≤ n := by exact_mod_cast hn_N
    rw [Real.Close, Real.dist_eq, Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N,
      Sequence.eval_coe, Sequence.eval_coe]
    rw [show ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
      abs_neg, abs_of_pos (by positivity)]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith

example : ¬ ((fun n:ℕ ↦ f_9_9_11 (n+1:ℝ)):Sequence).equiv ((fun n:ℕ ↦ f_9_9_11 ((n+1)+1/(n+1:ℝ))):Sequence) := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hN, _, hclose⟩ := h 1 (by norm_num)
  simp at hN
  lift N to ℕ using hN
  have hNm : (N : ℤ) ≥ ((fun n:ℕ ↦ f_9_9_11 (n+1:ℝ):Sequence).from N).m := by
    dsimp [Sequence.from]
    omega
  have hc := hclose N hNm
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ le_rfl, Sequence.from_eval _ le_rfl,
    Sequence.eval_coe, Sequence.eval_coe] at hc
  dsimp [f_9_9_11] at hc
  have hdiff : ((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1 + 1 / ((N : ℝ) + 1)) ^ 2 =
      -(2 + 1 / ((N : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  rw [hdiff, abs_neg, abs_of_pos (by positivity)] at hc
  have hsq_pos : 0 < 1 / ((N : ℝ) + 1) ^ 2 := by positivity
  linarith

example : ¬ UniformContinuousOn f_9_9_11 .univ := by
  -- [Exercise solution]
  rw [UniformContinuousOn.iff_preserves_equiv]
  push Not
  refine ⟨fun n:ℕ ↦ (n+1:ℝ), fun n:ℕ ↦ (n+1)+1/(n+1:ℝ), fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨(N : ℤ), by simp, ?_, ?_⟩
    · dsimp [Sequence.from]
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_0 : 0 ≤ n := by omega
      have hn_N : n ≥ (N : ℤ) := by omega
      lift n to ℕ using hn_0
      have hnN : N ≤ n := by exact_mod_cast hn_N
      rw [Real.Close, Real.dist_eq, Sequence.from_eval _ hn_N, Sequence.from_eval _ hn_N,
        Sequence.eval_coe, Sequence.eval_coe]
      rw [show ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
        abs_neg, abs_of_pos (by positivity)]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith
  · intro h
    obtain ⟨N, hN, _, hclose⟩ := h 1 (by norm_num)
    simp at hN
    lift N to ℕ using hN
    have hNm : (N : ℤ) ≥ ((f_9_9_11 ∘ fun n:ℕ ↦ (n+1:ℝ):Sequence).from N).m := by
      dsimp [Sequence.from]
      omega
    have hc := hclose N hNm
    rw [Real.Close, Real.dist_eq, Sequence.from_eval _ le_rfl, Sequence.from_eval _ le_rfl,
      Sequence.eval_coe, Sequence.eval_coe, Function.comp_apply, Function.comp_apply] at hc
    dsimp [f_9_9_11] at hc
    have hdiff : ((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1 + 1 / ((N : ℝ) + 1)) ^ 2 =
        -(2 + 1 / ((N : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)] at hc
    have hsq_pos : 0 < 1 / ((N : ℝ) + 1) ^ 2 := by positivity
    linarith

/-- Proposition 9.9.12 / Exercise 9.9.3  -/
theorem UniformContinuousOn.ofCauchy  {X:Set ℝ} (f: ℝ → ℝ)
  (hf: UniformContinuousOn f X) {x: ℕ → ℝ} (hx: (x:Sequence).IsCauchy) (hmem : ∀ n, x n ∈ X) :
  (f ∘ x:Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe] at hx ⊢
  rw [UniformContinuousOn.iff] at hf
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hx δ hδ
  use N
  intro j hj k hk
  exact hclose (x k) (hmem k) (x j) (hmem j) (hN j hj k hk)

/-- Example 9.9.13 -/
example : ((fun n:ℕ ↦ 1/(n+1:ℝ)):Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  use N
  intro j hj k hk
  rw [Real.dist_eq, abs_le]
  have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hjpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  constructor <;> linarith

example (n:ℕ) : 1/(n+1:ℝ) ∈ Set.Ioo 0 2 := by
  -- [Exercise solution]
  constructor
  · positivity
  · calc 1 / ((n : ℝ) + 1) ≤ 1 / 1 := by gcongr; linarith
    _ < 2 := by norm_num

example : ¬ ((fun n:ℕ ↦ f_9_9_10 (1/(n+1:ℝ))):Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe]
  push Not
  use 1 / 2, by norm_num
  intro N
  use N + 1, by omega, N, le_rfl
  dsimp [f_9_9_10]
  rw [Real.dist_eq, one_div_one_div, one_div_one_div]
  push_cast
  rw [show ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) = 1 by ring, abs_of_pos (by norm_num)]
  norm_num

example : ¬ UniformContinuousOn f_9_9_10 (Set.Ioo 0 2) := by
  -- [Exercise solution]
  intro h
  have hcauchy : ((fun n:ℕ ↦ 1/(n+1:ℝ)):Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    use N
    intro j hj k hk
    rw [Real.dist_eq, abs_le]
    have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hjpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    constructor <;> linarith
  have hmem : ∀ n : ℕ, 1 / (n + 1 : ℝ) ∈ Set.Ioo 0 2 := by
    intro n
    constructor
    · positivity
    · calc 1 / ((n : ℝ) + 1) ≤ 1 / 1 := by gcongr; linarith
      _ < 2 := by norm_num
  have hfcauchy := UniformContinuousOn.ofCauchy f_9_9_10 h hcauchy hmem
  rw [Sequence.IsCauchy.coe] at hfcauchy
  obtain ⟨N, hN⟩ := hfcauchy (1 / 2) (by norm_num)
  have hdist := hN (N + 1) (by omega) N le_rfl
  dsimp [f_9_9_10] at hdist
  rw [Real.dist_eq, one_div_one_div, one_div_one_div] at hdist
  push_cast at hdist
  rw [show ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) = 1 by ring, abs_of_pos (by norm_num)] at hdist
  norm_num at hdist

/-- Corollary 9.9.14 / Exercise 9.9.4 -/
theorem UniformContinuousOn.limit_at_adherent  {X:Set ℝ} (f: ℝ → ℝ)
  (hf: UniformContinuousOn f X) {x₀:ℝ} (hx₀: AdherentPt x₀ X) :
  ∃ L:ℝ, (nhdsWithin x₀ X).Tendsto f (nhds L) := by
  -- [Exercise solution]
  obtain ⟨x, hx_mem, hx_tend⟩ := (limit_of_AdherentPt X x₀).mp hx₀
  have hx_cauchy : (x : Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe]
    intro ε hε
    rw [Metric.tendsto_atTop] at hx_tend
    obtain ⟨N, hN⟩ := hx_tend (ε / 2) (half_pos hε)
    use N
    intro j hj k hk
    exact le_of_lt (lt_of_le_of_lt (dist_triangle_right (x j) (x k) x₀)
      (by linarith [hN j hj, hN k hk]))
  have hfx_cauchy := UniformContinuousOn.ofCauchy f hf hx_cauchy hx_mem
  have hcauchy_seq : CauchySeq (f ∘ x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Sequence.IsCauchy.coe] at hfx_cauchy
    obtain ⟨N, hN⟩ := hfx_cauchy (ε / 2) (half_pos hε)
    use N
    intro j hj k hk
    linarith [hN j hj k hk]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
  use L
  rw [← Convergesto.iff, Convergesto.iff_conv]
  intro y hy_mem hy_tend
  have hequiv : (x : Sequence).equiv (y : Sequence) := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hx_tend hy_tend
    obtain ⟨N₁, hN₁⟩ := hx_tend (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hy_tend (ε / 2) (half_pos hε)
    refine ⟨(max N₁ N₂ : ℤ), by simp, ?_, ?_⟩
    · dsimp [Sequence.from]
    · intro n hn
      dsimp [Sequence.from] at hn
      have hn_0 : 0 ≤ n := by omega
      have hn_max : n ≥ (max N₁ N₂ : ℤ) := by omega
      lift n to ℕ using hn_0
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (by exact_mod_cast hn_max)
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (by exact_mod_cast hn_max)
      rw [Real.Close, Sequence.from_eval _ hn_max, Sequence.from_eval _ hn_max,
        Sequence.eval_coe, Sequence.eval_coe]
      exact le_of_lt (lt_of_le_of_lt (dist_triangle_right (x n) (y n) x₀)
        (by linarith [hN₁ n hn1, hN₂ n hn2]))
  have hfequiv := (UniformContinuousOn.iff_preserves_equiv f).mp hf x y hx_mem hy_mem hequiv
  rw [Sequence.equiv_iff] at hfequiv
  have hdiff : atTop.Tendsto (fun n : ℕ ↦ f (x n) - f (y n)) (nhds 0) := by
    have hcoe : atTop.Tendsto (fun n : ℕ ↦ (n : ℤ)) .atTop := tendsto_natCast_atTop_atTop
    convert hfequiv.comp hcoe using 1
    ext n
    simp
  convert hL.sub hdiff using 1
  · ext n
    simp
  · simp

/-- Proposition 9.9.15 / Exercise 9.9.5 -/
theorem UniformContinuousOn.of_bounded {E X:Set ℝ} {f: ℝ → ℝ}
  (hf: UniformContinuousOn f X) (hEX: E ⊆ X) (hE: Bornology.IsBounded E) :
  Bornology.IsBounded (f '' E) := by
  -- [Exercise solution]
  rw [← BddOn.iff']
  by_contra hnot
  simp only [BddOn, not_exists, not_forall, not_le] at hnot
  choose x hxE hfx using fun n : ℕ ↦ hnot (n : ℝ)
  rw [isBounded_def] at hE
  obtain ⟨M, _, hEM⟩ := hE
  have hx_Icc : ∀ n, x n ∈ Set.Icc (-M) M := fun n ↦ hEM (hxE n)
  have ⟨j, hj, ⟨L, _, hconv⟩⟩ :=
    (Heine_Borel (.Icc (-M) M)).mp ⟨isClosed_Icc, Icc_bounded (-M) M⟩ x hx_Icc
  have hsub_cauchy : ((fun k ↦ x (j k)) : Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe]
    intro ε hε
    rw [Metric.tendsto_atTop] at hconv
    obtain ⟨K, hK⟩ := hconv (ε / 2) (half_pos hε)
    use K
    intro a ha b hb
    exact le_of_lt (lt_of_le_of_lt (dist_triangle_right (x (j a)) (x (j b)) L)
      (by linarith [hK a ha, hK b hb]))
  have hf_cauchy := UniformContinuousOn.ofCauchy f hf hsub_cauchy (fun k ↦ hEX (hxE (j k)))
  have hcauchy_seq : CauchySeq (fun k ↦ f (x (j k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Sequence.IsCauchy.coe] at hf_cauchy
    obtain ⟨K, hK⟩ := hf_cauchy (ε / 2) (half_pos hε)
    use K
    intro a ha b hb
    have hdist := hK a ha b hb
    dsimp at hdist
    linarith
  obtain ⟨L', hL'⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
  rw [Metric.tendsto_atTop] at hL'
  obtain ⟨K, hK⟩ := hL' 1 (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (K : ℝ) (|L'| + 1))
  have hkK : K ≤ k := by
    have : (K : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
    exact_mod_cast le_of_lt this
  have hdist := hK k hkK
  rw [Real.dist_eq] at hdist
  have h1 : |f (x (j k))| ≤ |L'| + 1 := by
    have := abs_sub_abs_le_abs_sub (f (x (j k))) L'
    linarith
  have h2 : (k : ℝ) ≤ j k := by exact_mod_cast why_7_6_3 hj k
  have h3 : (j k : ℝ) < |f (x (j k))| := hfx (j k)
  have h4 : |L'| + 1 < k := lt_of_le_of_lt (le_max_right _ _) hk
  linarith

/-- Theorem 9.9.16 -/
theorem UniformContinuousOn.of_continuousOn {a b:ℝ} {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b)) :
  UniformContinuousOn f (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  by_contra h; rw [iff_preserves_equiv] at h
  simp [-Set.mem_Icc] at h
  obtain ⟨x, hx, y, hy, hequiv, ε, hε, h⟩ := h
  set E : Set ℕ := {n | ¬ ε.Close (f (x n)) (f (y n)) }
  have hE : Infinite E := by
    rw [←not_finite_iff_infinite]
    by_contra! this
    replace : ε.EventuallyCloseSeqs (fun n ↦ f (x n):Sequence) (fun n ↦ f (y n):Sequence) := by
      -- [Exercise solution]
      have hfin : E.Finite := this
      obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨(M : ℤ) + 1, by simp; omega, ?_, ?_⟩
      · dsimp [Sequence.from]
      · intro n hn
        dsimp [Sequence.from] at hn
        have hn_0 : 0 ≤ n := by omega
        have hn_M : n ≥ (M : ℤ) + 1 := by omega
        lift n to ℕ using hn_0
        have hn_not_E : n ∉ E := by
          intro hnE
          have := hM hnE
          omega
        simp only [E, Set.mem_ofPred_eq, not_not] at hn_not_E
        rw [Sequence.from_eval _ hn_M, Sequence.from_eval _ hn_M, Sequence.eval_coe, Sequence.eval_coe]
        exact hn_not_E
    -- [Exercise solution]
    have hnot : ¬ ε.EventuallyCloseSeqs (fun n ↦ f (x n):Sequence) (fun n ↦ f (y n):Sequence) := by
      simpa [-Set.mem_Icc] using h
    exact hnot this
  observe : Countable E
  set n : ℕ → ℕ := Nat.nth (· ∈ E)
  rw [Set.infinite_coe_iff] at hE
  have hmono : StrictMono n := by apply_rules [Nat.nth_strictMono]
  have hmem (j:ℕ) : n j ∈ E := j.nth_mem_of_infinite hE
  have hsep (j:ℕ) : |f (x (n j)) - f (y (n j))| > ε := by
    specialize hmem j
    simpa [E, Real.Close, Real.dist_eq] using hmem
  observe hxmem : ∀ j, x (n j) ∈ Set.Icc a b
  observe hymem : ∀ j, y (n j) ∈ Set.Icc a b
  observe hclosed : IsClosed (.Icc a b)
  observe hbounded : Bornology.IsBounded (.Icc a b)
  have ⟨ j, hj, ⟨ L, hL, hconv⟩ ⟩ := (Heine_Borel (.Icc a b)).mp ⟨ hclosed, hbounded ⟩ _ hxmem
  replace hcont := ContinuousOn.continuousWithinAt hcont hL
  have hconv' := hconv.comp_of_continuous hcont (fun k ↦ hxmem (j k))
  rw [Sequence.equiv_iff] at hequiv
  replace hequiv : atTop.Tendsto (fun k ↦ x (n (j k)) - y (n (j k))) (nhds 0) := by
    observe hj' : atTop.Tendsto j .atTop
    observe hn' : atTop.Tendsto n .atTop
    observe hcoe : atTop.Tendsto (fun n:ℕ ↦ (n:ℤ)) .atTop
    exact hequiv.comp (hcoe.comp (hn'.comp hj'))
  have hyconv : atTop.Tendsto (fun k ↦ y (n (j k))) (nhds L) := by
    convert hconv.sub hequiv with k
    . abel
    simp
  replace hyconv := hyconv.comp_of_continuous hcont (fun k ↦ hymem (j k))
  have : atTop.Tendsto (fun k ↦ f (x (n (j k))) - f (y (n (j k)))) (nhds 0) := by
    convert hconv'.sub hyconv; simp
  -- [Exercise solution]
  rw [Metric.tendsto_atTop] at this
  obtain ⟨K, hK⟩ := this ε hε
  have hdist := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at hdist
  linarith [hsep (j K)]


/-- Exercise 9.9.6 -/
theorem UniformContinuousOn.comp {X Y: Set ℝ} {f g:ℝ → ℝ}
  (hf: UniformContinuousOn f X) (hg: UniformContinuousOn g Y)
  (hrange: f '' X ⊆ Y) : UniformContinuousOn (g ∘ f) X := by
  -- [Exercise solution]
  rw [UniformContinuousOn.iff] at hf hg ⊢
  intro ε hε
  obtain ⟨η, hη, hg_close⟩ := hg ε hε
  obtain ⟨δ, hδ, hf_close⟩ := hf η hη
  use δ, hδ
  intro x₀ hx₀ x hx hdx
  have hfx₀ : f x₀ ∈ Y := hrange ⟨x₀, hx₀, rfl⟩
  have hfx : f x ∈ Y := hrange ⟨x, hx, rfl⟩
  exact hg_close (f x₀) hfx₀ (f x) hfx (hf_close x₀ hx₀ x hx hdx)

end Chapter9
