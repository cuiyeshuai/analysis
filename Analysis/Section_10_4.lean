import Mathlib.Tactic
import Analysis.Section_9_3
import Analysis.Section_9_4
import Analysis.Section_10_1

/-!
# Analysis I, Section 10.4: Inverse functions and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The inverse function theorem.

-/

open Chapter9
namespace Chapter10

/-- Lemma 10.4.1 -/
theorem _root_.HasDerivWithinAt.of_inverse {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀ f'x₀ g'y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  g'y₀ * f'x₀ = 1 := by
  -- This proof is written to follow the structure of the original text.
  have h1 : HasDerivWithinAt id (g'y₀ * f'x₀) X x₀ := by
    apply (hf.of_comp hfx₀ hfXY _).congr _ (hgf _ hx₀).symm <;> grind
  observe h2 : HasDerivWithinAt id 1 X x₀
  solve_by_elim [derivative_unique]

theorem _root_.HasDerivWithinAt.of_inverse' {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀ f'x₀ g'y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  g'y₀ = 1/f'x₀ :=
    eq_one_div_of_mul_eq_one_left (hf.of_inverse hfXY hgf hx₀ hfx₀ hcluster hg)

theorem _root_.HasDerivWithinAt.of_inverse_of_zero_deriv {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f 0 X x₀) :
  ¬ DifferentiableWithinAt ℝ g Y y₀ := by
  by_contra this; rw [DifferentiableWithinAt.iff] at this; choose _ hg using this
  apply hf.of_inverse at hg <;> grind

example : ¬ DifferentiableWithinAt ℝ (fun x:ℝ ↦ x^(1/3:ℝ)) (.Ici 0) 0 := by
  -- [Exercise solution]
  have hfXY : ∀ x ∈ Set.Ici (0:ℝ), x^3 ∈ Set.Ici (0:ℝ) := by
    intro x hx
    exact pow_nonneg (Set.mem_Ici.mp hx) 3
  have hgf : ∀ x ∈ Set.Ici (0:ℝ), (x^3)^(1/3:ℝ) = x := by
    intro x hx
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul (Set.mem_Ici.mp hx)]
    norm_num
  have hcluster : ClusterPt (0:ℝ) (.principal (Set.Ici 0 \ {0})) := by
    rw [← AdherentPt_def]
    intro ε hε
    refine ⟨ε / 2, ⟨Set.mem_Ici.mpr (by positivity), ne_of_gt (by positivity)⟩, ?_⟩
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hf : HasDerivWithinAt (fun x:ℝ ↦ x^3) 0 (.Ici 0) 0 := by
    have hpow := (HasDerivWithinAt.of_pow 3 (0:ℝ)).mono (Set.subset_univ (Set.Ici (0:ℝ)))
    norm_num at hpow
    exact hpow
  exact hf.of_inverse_of_zero_deriv hfXY hgf (by simp) (by norm_num) hcluster

/-- Theorem 10.4.2 (Inverse function theorem) -/
theorem inverse_function_theorem {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgYX: ∀ y ∈ Y, g y ∈ X)
  (hgf: ∀ x ∈ X, g (f x) = x) (hfg: ∀ y ∈ Y, f (g y) = y)
  {x₀ y₀ f'x₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀) (hne : f'x₀ ≠ 0)
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: ContinuousWithinAt g Y y₀) :
    HasDerivWithinAt g (1/f'x₀) Y y₀ := by
    -- This proof is written to follow the structure of the original text.
    rw [HasDerivWithinAt.iff, ←Convergesto.iff, Convergesto.iff_conv _ _]
    intro y hy hconv
    set x : ℕ → ℝ := fun n ↦ g (y n)
    have hy' : ∀ n, y n ∈ Y := by aesop
    have hy₀: y₀ ∈ Y := by aesop
    have hx : ∀ n, x n ∈ X \ {x₀}:= by
      -- [Exercise solution]
      intro n
      refine ⟨hgYX (y n) (hy' n), ?_⟩
      intro hxeq
      have hyn : y n = y₀ := by
        calc y n = f (g (y n)) := (hfg (y n) (hy' n)).symm
          _ = f x₀ := by simp only [x] at hxeq; rw [hxeq]
          _ = y₀ := hfx₀
      exact (hy n).2 hyn
    replace hconv := hconv.comp_of_continuous hg hy'
    have hgy₀ : g y₀ = x₀ := by aesop
    rw [HasDerivWithinAt.iff, ←Convergesto.iff, Convergesto.iff_conv _ _] at hf
    convert (hf _ hx _).inv₀ _ using 2 with n <;> grind

/-- Exercise 10.4.1(a) -/
example {n:ℕ} : ContinuousOn (fun x:ℝ ↦ x^(1/(n:ℝ))) (.Ioi 0) := by
  -- [Exercise solution]
  exact Continuous.exp' (1 / (n : ℝ))

private lemma hasDerivWithinAt_rpow_inv_nat {n:ℕ} {x:ℝ} (hx: x ∈ Set.Ioi 0) :
  HasDerivWithinAt (fun x:ℝ ↦ x^(1/(n:ℝ))) ((n:ℝ)⁻¹ * x^((n:ℝ)⁻¹-1)) (.Ioi 0) x := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero, Real.rpow_zero, inv_zero, zero_mul]
    exact hasDerivWithinAt_const x (.Ioi 0) (1 : ℝ)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    set x₀ : ℝ := x ^ (1 / (n : ℝ))
    have hx₀ : x₀ ∈ Set.Ioi (0 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hfXY : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ n ∈ Set.Ioi (0 : ℝ) := by
      intro y hy
      exact pow_pos (Set.mem_Ioi.mp hy) n
    have hgYX : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (1 / (n : ℝ)) ∈ Set.Ioi (0 : ℝ) := by
      intro y hy
      exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _
    have hgf : ∀ y ∈ Set.Ioi (0 : ℝ), (y ^ n) ^ (1 / (n : ℝ)) = y := by
      intro y hy
      have hy_pos : 0 < y := Set.mem_Ioi.mp hy
      rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy_pos.le, mul_one_div_cancel hn_ne, Real.rpow_one]
    have hfg : ∀ y ∈ Set.Ioi (0 : ℝ), (y ^ (1 / (n : ℝ))) ^ n = y := by
      intro y hy
      have hy_pos : 0 < y := Set.mem_Ioi.mp hy
      rw [← Real.rpow_natCast (y ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hy_pos.le,
        one_div_mul_cancel hn_ne, Real.rpow_one]
    have hfx₀ : x₀ ^ n = x := hfg x hx
    have hf_deriv : HasDerivWithinAt (fun y:ℝ ↦ y ^ n) ((n : ℝ) * x₀ ^ (n - 1)) (.Ioi 0) x₀ := by
      have hpow := (HasDerivWithinAt.of_pow n x₀).mono (Set.subset_univ (Set.Ioi (0 : ℝ)))
      have hexp : x₀ ^ ((n : ℤ) - 1) = x₀ ^ (n - 1) := by
        rw [← zpow_natCast, Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]
      rwa [hexp] at hpow
    have hf_ne : (n : ℝ) * x₀ ^ (n - 1) ≠ 0 := mul_ne_zero hn_ne (pow_ne_zero (n - 1) hx₀.ne')
    have hg_cont : ContinuousWithinAt (fun y:ℝ ↦ y ^ (1 / (n : ℝ))) (.Ioi 0) x :=
      (Continuous.exp' (1 / (n : ℝ))).continuousWithinAt hx
    have hinv := inverse_function_theorem hfXY hgYX hgf hfg hx₀ hfx₀ hf_ne hf_deriv hg_cont
    have hval : 1 / ((n : ℝ) * x₀ ^ (n - 1)) = (n : ℝ)⁻¹ * x ^ ((n : ℝ)⁻¹ - 1) := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]
      have hx₀_pow : x₀ ^ (n - 1) = x ^ (1 - (n : ℝ)⁻¹) := by
        dsimp [x₀]
        rw [← Real.rpow_natCast (x ^ (1 / (n : ℝ))) (n - 1), ← Real.rpow_mul hx_pos.le, hn1,
          one_div, mul_sub, mul_one, inv_mul_cancel₀ hn_ne]
      rw [hx₀_pow, one_div, mul_inv, ← Real.rpow_neg hx_pos.le, neg_sub]
    rwa [hval] at hinv

/-- Exercise 10.4.1(b) -/
example {n:ℕ} {x:ℝ} (hx: x ∈ Set.Ioi 0) : HasDerivWithinAt (fun x:ℝ ↦ x^(1/(n:ℝ)))
  ((n:ℝ)⁻¹ * x^((n:ℝ)⁻¹-1)) (.Ioi 0) x := by
  -- [Exercise solution]
  exact hasDerivWithinAt_rpow_inv_nat hx

private lemma hasDerivWithinAt_rpow_rat (q:ℚ) {x:ℝ} (hx: x ∈ Set.Ioi 0) :
  HasDerivWithinAt (fun x:ℝ ↦ x^(q:ℝ)) (q * x^(q-1:ℝ)) (.Ioi 0) x := by
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr q.pos
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have h1 : HasDerivWithinAt (fun y:ℝ ↦ y ^ (1 / (b : ℝ)))
      ((b : ℝ)⁻¹ * x ^ ((b : ℝ)⁻¹ - 1)) (.Ioi 0) x :=
    hasDerivWithinAt_rpow_inv_nat hx
  set y₀ : ℝ := x ^ (1 / (b : ℝ))
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos hx_pos _
  have h2 : HasDerivWithinAt (fun z:ℝ ↦ z ^ a) ((a : ℝ) * y₀ ^ (a - 1)) (.univ \ {0}) y₀ :=
    HasDerivWithinAt.of_zpow a y₀ hy₀_pos.ne'
  have hfX : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (1 / (b : ℝ)) ∈ (.univ \ {0} : Set ℝ) := by
    intro y hy
    refine ⟨trivial, ?_⟩
    exact (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _).ne'
  have hcomp := h1.of_comp rfl hfX h2
  have hcongr : ∀ y ∈ Set.Ioi (0 : ℝ), (y ^ (1 / (b : ℝ))) ^ a = y ^ (q : ℝ) := by
    intro y hy
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    rw [← Real.rpow_intCast (y ^ (1 / (b : ℝ))) a, ← Real.rpow_mul hy_pos.le]
    congr 1
    rw [Rat.cast_def, one_div, mul_comm, ← div_eq_mul_inv]
  have hderiv_eq : ((a : ℝ) * y₀ ^ (a - 1)) * ((b : ℝ)⁻¹ * x ^ ((b : ℝ)⁻¹ - 1)) =
      (q : ℝ) * x ^ ((q : ℝ) - 1) := by
    have hy₀_pow : y₀ ^ (a - 1) = x ^ ((b : ℝ)⁻¹ * ((a : ℝ) - 1)) := by
      dsimp [y₀]
      rw [← Real.rpow_intCast (x ^ (1 / (b : ℝ))) (a - 1), ← Real.rpow_mul hx_pos.le, one_div]
      push_cast
      rfl
    rw [hy₀_pow]
    calc ((a : ℝ) * x ^ ((b : ℝ)⁻¹ * ((a : ℝ) - 1))) * ((b : ℝ)⁻¹ * x ^ ((b : ℝ)⁻¹ - 1))
        = ((a : ℝ) * (b : ℝ)⁻¹) * (x ^ ((b : ℝ)⁻¹ * ((a : ℝ) - 1)) * x ^ ((b : ℝ)⁻¹ - 1)) := by ring
      _ = (q : ℝ) * x ^ ((b : ℝ)⁻¹ * ((a : ℝ) - 1) + ((b : ℝ)⁻¹ - 1)) := by
          rw [← Real.rpow_add hx_pos, Rat.cast_def, div_eq_mul_inv]
      _ = (q : ℝ) * x ^ ((q : ℝ) - 1) := by
          congr 2
          rw [Rat.cast_def, div_eq_mul_inv]
          ring
  refine (hcomp.congr (fun y hy ↦ (hcongr y hy).symm) (hcongr x hx).symm).congr_deriv hderiv_eq

/-- Exercise 10.4.2(a) -/
example (q:ℚ) {x:ℝ} (hx: x ∈ Set.Ioi 0) :
  HasDerivWithinAt (fun x:ℝ ↦ x^(q:ℝ)) (q * x^(q-1:ℝ)) (.Ioi 0) x := by
  -- [Exercise solution]
  exact hasDerivWithinAt_rpow_rat q hx

private lemma tendsto_rpow_rat_one (q:ℚ) :
  (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^(q:ℝ)-1)/(x-1)) (nhds q) := by
  have hderiv := hasDerivWithinAt_rpow_rat q (x := 1) (by norm_num)
  rw [HasDerivWithinAt.iff] at hderiv
  simpa using hderiv

/-- Exercise 10.4.2(b) -/
example (q:ℚ) : (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^(q:ℝ)-1)/(x-1)) (nhds q) := by
  -- [Exercise solution]
  exact tendsto_rpow_rat_one q

private lemma tendsto_rpow_real_one (α:ℝ) :
  (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^α-1^α)/(x-1)) (nhds α) := by
  rw [← Convergesto.iff]
  intro ε hε
  obtain ⟨q₁, hq₁_low, hq₁_high⟩ := exists_rat_btwn (show α - ε < α by linarith)
  obtain ⟨q₂, hq₂_low, hq₂_high⟩ := exists_rat_btwn (show α < α + ε by linarith)
  have ht1 : Convergesto (.Ioi 0 \ {1}) (fun x:ℝ ↦ (x^(q₁:ℝ)-1)/(x-1)) q₁ 1 := by
    rw [Convergesto.iff]; exact tendsto_rpow_rat_one q₁
  have ht2 : Convergesto (.Ioi 0 \ {1}) (fun x:ℝ ↦ (x^(q₂:ℝ)-1)/(x-1)) q₂ 1 := by
    rw [Convergesto.iff]; exact tendsto_rpow_rat_one q₂
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := ht1 ((q₁ : ℝ) - (α - ε)) (by linarith)
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := ht2 ((α + ε) - (q₂ : ℝ)) (by linarith)
  use min δ₁ δ₂, lt_min hδ₁ hδ₂
  intro x ⟨⟨hx_pos, hx_ne⟩, hx_l, hx_u⟩
  have hx₁ : x ∈ (.Ioi 0 \ {1}) ∩ Set.Ioo (1 - δ₁) (1 + δ₁) := by
    refine ⟨⟨hx_pos, hx_ne⟩, ?_, ?_⟩
    · linarith [min_le_left δ₁ δ₂]
    · linarith [min_le_left δ₁ δ₂]
  have hx₂ : x ∈ (.Ioi 0 \ {1}) ∩ Set.Ioo (1 - δ₂) (1 + δ₂) := by
    refine ⟨⟨hx_pos, hx_ne⟩, ?_, ?_⟩
    · linarith [min_le_right δ₁ δ₂]
    · linarith [min_le_right δ₁ δ₂]
  have hlow := (abs_lt.mp (hclose₁ x hx₁)).1
  have hhigh := (abs_lt.mp (hclose₂ x hx₂)).2
  have h_bounds : (x^(q₁:ℝ)-1)/(x-1) ≤ (x^α-1^α)/(x-1) ∧ (x^α-1^α)/(x-1) ≤ (x^(q₂:ℝ)-1)/(x-1) := by
    rw [Real.one_rpow]
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hp1 : x^α ≤ x^(q₁:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hlt.le hq₁_high.le
      have hp2 : x^(q₂:ℝ) ≤ x^α :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hlt.le hq₂_low.le
      have hneg : x - 1 < 0 := sub_neg.mpr hlt
      constructor
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (sub_le_sub_right hp1 1) (inv_nonpos.mpr hneg.le)
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (sub_le_sub_right hp2 1) (inv_nonpos.mpr hneg.le)
    · have hp1 : x^(q₁:ℝ) ≤ x^α :=
        Real.rpow_le_rpow_of_exponent_le hgt.le hq₁_high.le
      have hp2 : x^α ≤ x^(q₂:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hgt.le hq₂_low.le
      have hpos : 0 < x - 1 := sub_pos.mpr hgt
      constructor
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hp1 1) (inv_nonneg.mpr hpos.le)
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hp2 1) (inv_nonneg.mpr hpos.le)
  rw [abs_lt]
  constructor <;> linarith

/-- Exercise 10.4.3(a) -/
example (α:ℝ) : (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^α-1^α)/(x-1)) (nhds α) := by
  -- [Exercise solution]
  exact tendsto_rpow_real_one α

/-- Exercise 10.4.3(b) -/
example (α:ℝ) {x:ℝ} (hx: x ∈ Set.Ioi 0) : HasDerivWithinAt (fun x:ℝ ↦ x^α) (α * x^(α-1)) (.Ioi 0) x := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff, ← Convergesto.iff]
  have hx_pos : 0 < x := hx
  have hxpow_pos : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx_pos _
  have ht1 : Convergesto (.Ioi 0 \ {1}) (fun y:ℝ ↦ (y^α-1^α)/(y-1)) α 1 := by
    rw [Convergesto.iff]; exact tendsto_rpow_real_one α
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := ht1 (ε / x ^ (α - 1)) (div_pos hε hxpow_pos)
  use x * δ₁, mul_pos hx_pos hδ₁
  intro z ⟨⟨hz_pos, hz_ne⟩, hz_l, hz_u⟩
  set y : ℝ := z / x
  have hy_pos : 0 < y := div_pos hz_pos hx_pos
  have hy_ne : y ≠ 1 := by
    intro hy1
    apply hz_ne
    have : z = x := by
      dsimp [y] at hy1
      exact (div_eq_one_iff_eq hx_pos.ne').mp hy1
    exact this
  have hy_mem : y ∈ (.Ioi 0 \ {1}) ∩ Set.Ioo (1 - δ₁) (1 + δ₁) := by
    refine ⟨⟨hy_pos, hy_ne⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ hx_pos]
      linarith
    · rw [div_lt_iff₀ hx_pos]
      linarith
  have hy_close := hclose₁ y hy_mem
  have hquot : (z ^ α - x ^ α) / (z - x) = x ^ (α - 1) * ((y ^ α - 1 ^ α) / (y - 1)) := by
    have hz_eq : z = x * y := by
      dsimp [y]
      field_simp [hx_pos.ne']
    have hx_split : x ^ α = x ^ (α - 1) * x := by
      calc x ^ α = x ^ ((α - 1) + 1) := by congr 1; ring
        _ = x ^ (α - 1) * x ^ (1 : ℝ) := Real.rpow_add hx_pos (α - 1) 1
        _ = x ^ (α - 1) * x := by rw [Real.rpow_one]
    rw [hz_eq, Real.mul_rpow hx_pos.le hy_pos.le, Real.one_rpow]
    have hy1_ne : y - 1 ≠ 0 := sub_ne_zero.mpr hy_ne
    calc (x ^ α * y ^ α - x ^ α) / (x * y - x)
        = (x ^ α / x) * ((y ^ α - 1) / (y - 1)) := by
          field_simp [hx_pos.ne', hy1_ne]
      _ = x ^ (α - 1) * ((y ^ α - 1) / (y - 1)) := by
          rw [hx_split, mul_div_cancel_right₀ _ hx_pos.ne']
  dsimp only
  rw [hquot]
  calc |x ^ (α - 1) * ((y ^ α - 1 ^ α) / (y - 1)) - α * x ^ (α - 1)|
      = |x ^ (α - 1) * ((y ^ α - 1 ^ α) / (y - 1) - α)| := by congr 1; ring
    _ = |x ^ (α - 1)| * |(y ^ α - 1 ^ α) / (y - 1) - α| := abs_mul _ _
    _ = x ^ (α - 1) * |(y ^ α - 1 ^ α) / (y - 1) - α| := by rw [abs_of_pos hxpow_pos]
    _ < x ^ (α - 1) * (ε / x ^ (α - 1)) := mul_lt_mul_of_pos_left hy_close hxpow_pos
    _ = ε := mul_div_cancel₀ ε hxpow_pos.ne'

end Chapter10
