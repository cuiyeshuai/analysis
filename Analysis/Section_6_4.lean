import Mathlib.Tactic
import Analysis.Section_6_3

/-!
# Analysis I, Section 6.4: Limsup, liminf, and limit points

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Lim sup and lim inf of sequences
- Limit points of sequences
- Comparison and squeeze tests
- Completeness of the reals

-/

abbrev Real.Adherent (ε:ℝ) (a:Chapter6.Sequence) (x:ℝ) := ∃ n ≥ a.m, ε.Close (a n) x

abbrev Real.ContinuallyAdherent (ε:ℝ) (a:Chapter6.Sequence) (x:ℝ) :=
  ∀ N ≥ a.m, ε.Adherent (a.from N) x

namespace Chapter6

open EReal

abbrev Sequence.LimitPoint (a:Sequence) (x:ℝ) : Prop :=
  ∀ ε > (0:ℝ), ε.ContinuallyAdherent a x

theorem Sequence.limit_point_def (a:Sequence) (x:ℝ) :
  a.LimitPoint x ↔ ∀ ε > 0, ∀ N ≥ a.m, ∃ n ≥ N, |a n - x| ≤ ε := by
    -- [Exercise solution]
    unfold LimitPoint Real.ContinuallyAdherent Real.Adherent
    constructor
    · intro h ε hε N hN
      obtain ⟨n, hn, hclose⟩ := h ε hε N hN
      have hn' : n ≥ N := by simp at hn; exact hn.2
      rw [Real.close_def, Real.dist_eq, a.from_eval hn'] at hclose
      exact ⟨n, hn', hclose⟩
    · intro h ε hε N hN
      obtain ⟨n, hn, hclose⟩ := h ε hε N hN
      refine ⟨n, by simp [hN, hn], ?_⟩
      rw [Real.close_def, Real.dist_eq, a.from_eval hn]
      exact hclose

noncomputable abbrev Example_6_4_3 : Sequence := (fun (n:ℕ) ↦ 1 - (10:ℝ)^(-(n:ℤ)-1))

/-- Example 6.4.3 (a) -/
example : (0.1:ℝ).Adherent Example_6_4_3 0.8 := by
  -- [Exercise solution]
  refine ⟨0, by simp, ?_⟩
  rw [Real.close_def, Real.dist_eq]
  simp
  norm_num

/-- Example 6.4.3 (b) -/
example : ¬ (0.1:ℝ).ContinuallyAdherent Example_6_4_3 0.8 := by
  -- [Exercise solution]
  intro h
  obtain ⟨n, hn, hclose⟩ := h 1 (by simp)
  have hn1 : n ≥ 1 := by simp at hn; exact hn
  have hn0 : n ≥ 0 := by omega
  rw [Real.close_def, Real.dist_eq, Sequence.from_eval _ hn1] at hclose
  simp [hn0] at hclose
  have hpow : (10:ℝ) ^ (-n - 1) ≤ (10:ℝ) ^ (-2:ℤ) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  norm_num at hpow
  rw [abs_le] at hclose
  linarith

/-- Example 6.4.3 (c) -/
example : (0.1:ℝ).ContinuallyAdherent Example_6_4_3 1 := by
  -- [Exercise solution]
  intro N hN
  have hN0 : N ≥ 0 := by simp at hN; exact hN
  refine ⟨N, by simp [hN], ?_⟩
  rw [Real.close_def, Real.dist_eq, Sequence.from_eval _ (le_refl N)]
  simp [hN0]
  calc
    (10:ℝ) ^ (-N - 1) ≤ (10:ℝ) ^ (-1:ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num); omega
    _ = 0.1 := by norm_num

/-- Example 6.4.3 (d) -/
example : Example_6_4_3.LimitPoint 1 := by
  -- [Exercise solution]
  rw [Sequence.limit_point_def]
  intro ε hε N hN
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  set n : ℤ := max N (K:ℤ)
  have hnN : n ≥ N := le_max_left _ _
  have hn0 : n ≥ 0 := by simp at hN; omega
  refine ⟨n, hnN, ?_⟩
  simp [hn0]
  have hKn : K ≤ n.toNat := by omega
  have hlt : (n.toNat + 1 : ℕ) ≤ 10 ^ (n.toNat + 1) := by
    have := Nat.lt_pow_self (a := 10) (n := n.toNat + 1) (by norm_num)
    omega
  calc
    (10:ℝ) ^ (-n - 1) = ((10:ℝ) ^ (n.toNat + 1))⁻¹ := by
      rw [show (-n - 1 : ℤ) = -((n.toNat + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    _ ≤ ((n.toNat + 1 : ℕ) : ℝ)⁻¹ := by
      gcongr; exact_mod_cast hlt
    _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = 1 / ((K:ℝ) + 1) := by push_cast; rw [one_div]
    _ ≤ ε := le_of_lt hK

noncomputable abbrev Example_6_4_4 : Sequence :=
  (fun (n:ℕ) ↦ (-1:ℝ)^n * (1 + (10:ℝ)^(-(n:ℤ)-1)))

/-- Example 6.4.4 (a) -/
example : (0.1:ℝ).Adherent Example_6_4_4 1 := by
  -- [Exercise solution]
  refine ⟨0, by simp, ?_⟩
  rw [Real.close_def, Real.dist_eq]
  simp
  norm_num

/-- Example 6.4.4 (b) -/
example : (0.1:ℝ).ContinuallyAdherent Example_6_4_4 1 := by
  -- [Exercise solution]
  intro N hN
  have hN0 : N ≥ 0 := by simp at hN; exact hN
  set n : ℤ := 2 * N
  have hnN : n ≥ N := by omega
  have hn0 : n ≥ 0 := by omega
  refine ⟨n, by simp [hN, hnN], ?_⟩
  rw [Real.close_def, Real.dist_eq, Sequence.from_eval _ hnN]
  simp [hn0]
  have heven : Even n.toNat := ⟨N.toNat, by omega⟩
  rw [heven.neg_one_pow, one_mul, show 1 + (10:ℝ) ^ (-n - 1) - 1 = (10:ℝ) ^ (-n - 1) by ring,
    abs_of_pos (by positivity)]
  calc
    (10:ℝ) ^ (-n - 1) ≤ (10:ℝ) ^ (-1:ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num); omega
    _ = 0.1 := by norm_num

/-- Example 6.4.4 (c) -/
example : Example_6_4_4.LimitPoint 1 := by
  -- [Exercise solution]
  rw [Sequence.limit_point_def]
  intro ε hε N hN
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  set m : ℤ := max N (K:ℤ)
  set n : ℤ := 2 * m
  have hm0 : m ≥ 0 := by simp at hN; omega
  have hnN : n ≥ N := by omega
  have hn0 : n ≥ 0 := by omega
  refine ⟨n, hnN, ?_⟩
  simp [hn0]
  have heven : Even n.toNat := ⟨m.toNat, by omega⟩
  rw [heven.neg_one_pow, one_mul, show 1 + (10:ℝ) ^ (-n - 1) - 1 = (10:ℝ) ^ (-n - 1) by ring,
    abs_of_pos (by positivity)]
  have hKn : K ≤ n.toNat := by omega
  have hlt : (n.toNat + 1 : ℕ) ≤ 10 ^ (n.toNat + 1) := by
    have := Nat.lt_pow_self (a := 10) (n := n.toNat + 1) (by norm_num)
    omega
  calc
    (10:ℝ) ^ (-n - 1) = ((10:ℝ) ^ (n.toNat + 1))⁻¹ := by
      rw [show (-n - 1 : ℤ) = -((n.toNat + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    _ ≤ ((n.toNat + 1 : ℕ) : ℝ)⁻¹ := by
      gcongr; exact_mod_cast hlt
    _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = 1 / ((K:ℝ) + 1) := by push_cast; rw [one_div]
    _ ≤ ε := le_of_lt hK

/-- Example 6.4.4 (d) -/
example : Example_6_4_4.LimitPoint (-1) := by
  -- [Exercise solution]
  rw [Sequence.limit_point_def]
  intro ε hε N hN
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  set m : ℤ := max N (K:ℤ)
  set n : ℤ := 2 * m + 1
  have hm0 : m ≥ 0 := by simp at hN; omega
  have hnN : n ≥ N := by omega
  have hn0 : n ≥ 0 := by omega
  refine ⟨n, hnN, ?_⟩
  simp [hn0]
  have hodd : Odd n.toNat := ⟨m.toNat, by omega⟩
  rw [hodd.neg_one_pow]
  rw [show -1 * (1 + (10:ℝ) ^ (-n - 1)) + 1 = -(10:ℝ) ^ (-n - 1) by ring,
    abs_neg, abs_of_pos (by positivity)]
  have hKn : K ≤ n.toNat := by omega
  have hlt : (n.toNat + 1 : ℕ) ≤ 10 ^ (n.toNat + 1) := by
    have := Nat.lt_pow_self (a := 10) (n := n.toNat + 1) (by norm_num)
    omega
  calc
    (10:ℝ) ^ (-n - 1) = ((10:ℝ) ^ (n.toNat + 1))⁻¹ := by
      rw [show (-n - 1 : ℤ) = -((n.toNat + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    _ ≤ ((n.toNat + 1 : ℕ) : ℝ)⁻¹ := by
      gcongr; exact_mod_cast hlt
    _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = 1 / ((K:ℝ) + 1) := by push_cast; rw [one_div]
    _ ≤ ε := le_of_lt hK

/-- Example 6.4.4 (e) -/
example : ¬ Example_6_4_4.LimitPoint 0 := by
  -- [Exercise solution]
  rw [Sequence.limit_point_def]
  push Not
  refine ⟨0.5, by norm_num, 0, by simp, ?_⟩
  intro n hn
  simp [hn]
  rw [abs_of_pos (by positivity)]
  have hpos : (0:ℝ) < (10:ℝ) ^ (-n - 1) := by positivity
  linarith

/-- Proposition 6.4.5 (a) / Exercise 6.4.1 -/
theorem Sequence.limit_point_of_limit {a:Sequence} {x:ℝ} (h: a.TendsTo x) : a.LimitPoint x := by
  -- [Exercise solution]
  rw [limit_point_def]
  rw [tendsTo_iff] at h
  intro ε hε N _
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨max N N₀, le_max_left _ _, ?_⟩
  exact hN₀ (max N N₀) (le_max_right _ _)

/-- Proposition 6.4.5 (b) / Exercise 6.4.1 -/
theorem Sequence.limit_point_of_limit_unique {a:Sequence} {x y:ℝ} (h: a.TendsTo x) (hy: a.LimitPoint y) : x = y := by
  -- [Exercise solution]
  by_contra hne
  have hxy : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := |x - y| / 3
  have hε : ε > 0 := by positivity
  rw [Sequence.tendsTo_iff] at h
  rw [Sequence.limit_point_def] at hy
  obtain ⟨N₁, hN₁⟩ := h ε hε
  obtain ⟨n, hn, hny⟩ := hy ε hε (max N₁ a.m) (le_max_right _ _)
  have hnx : |a n - x| ≤ ε := hN₁ n (le_trans (le_max_left _ _) hn)
  have htri : |x - y| ≤ |x - a n| + |a n - y| := by
    rw [←Real.dist_eq, ←Real.dist_eq, ←Real.dist_eq]
    exact dist_triangle x (a n) y
  rw [abs_sub_comm x (a n)] at htri
  dsimp only [ε] at hnx hny
  linarith

/--
  A technical issue uncovered by the formalization: the upper and lower sequences of a real
  sequence take values in the extended reals rather than the reals, so the definitions need to be
  adjusted accordingly.
-/
noncomputable abbrev Sequence.upperseq (a:Sequence) : ℤ → EReal := fun N ↦ (a.from N).sup

noncomputable abbrev Sequence.limsup (a:Sequence) : EReal :=
  sInf { x | ∃ N ≥ a.m, x = a.upperseq N }

noncomputable abbrev Sequence.lowerseq (a:Sequence) : ℤ → EReal := fun N ↦ (a.from N).inf

noncomputable abbrev Sequence.liminf (a:Sequence) : EReal :=
  sSup { x | ∃ N ≥ a.m, x = a.lowerseq N }

noncomputable abbrev Example_6_4_7 : Sequence := (fun (n:ℕ) ↦ (-1:ℝ)^n * (1 + (10:ℝ)^(-(n:ℤ)-1)))

example (n:ℕ) :
    Example_6_4_7.upperseq n = if Even n then 1 + (10:ℝ)^(-(n:ℤ)-1) else 1 + (10:ℝ)^(-(n:ℤ)-2) := by
  -- [Exercise solution]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · apply Sequence.sup_le_upper
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, EReal.coe_le_coe_iff]
      simp [hk0]
      have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
      rw [abs_le] at hpow
      have h1 : (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) ≤ 1 * (1 + (10:ℝ) ^ (-k - 1)) :=
        mul_le_mul_of_nonneg_right hpow.2 (by positivity)
      rw [one_mul] at h1
      have h2 : (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(n:ℤ) - 1) := by
        apply zpow_le_zpow_right₀ (by norm_num); omega
      linarith
    · have hn' : (n:ℤ) ≥ (Example_6_4_7.from n).m := by simp
      have hle := Sequence.le_sup hn'
      rw [Sequence.from_eval _ (le_refl (n:ℤ))] at hle
      dsimp [Sequence.upperseq]
      refine le_trans ?_ hle
      rw [show (1:EReal) + ((10:ℝ)^(-(n:ℤ)-1) : ℝ) = ((1 + (10:ℝ)^(-(n:ℤ)-1) : ℝ) : EReal) by push_cast; rfl,
        EReal.coe_le_coe_iff]
      simp [hn.neg_one_pow]
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · apply Sequence.sup_le_upper
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, EReal.coe_le_coe_iff]
      simp [hk0]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [(Nat.not_even_iff_odd.mp hn).neg_one_pow]
        have hpos1 : (0:ℝ) < (10:ℝ) ^ (-(n:ℤ) - 1) := by positivity
        have hpos2 : (0:ℝ) < (10:ℝ) ^ (-(n:ℤ) - 2) := by positivity
        linarith
      · have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
        rw [abs_le] at hpow
        have h1 : (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) ≤ 1 * (1 + (10:ℝ) ^ (-k - 1)) :=
          mul_le_mul_of_nonneg_right hpow.2 (by positivity)
        rw [one_mul] at h1
        have h2 : (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(n:ℤ) - 2) := by
          apply zpow_le_zpow_right₀ (by norm_num); omega
        linarith
    · have hn1 : (n:ℤ) + 1 ≥ (Example_6_4_7.from n).m := by simp
      have hle := Sequence.le_sup hn1
      rw [Sequence.from_eval _ (by omega : (n:ℤ) + 1 ≥ n)] at hle
      have heven1 : Even (n + 1) := Nat.even_add_one.mpr hn
      dsimp [Sequence.upperseq]
      refine le_trans ?_ hle
      rw [show (1:EReal) + ((10:ℝ)^(-(n:ℤ)-2) : ℝ) = ((1 + (10:ℝ)^(-(n:ℤ)-2) : ℝ) : EReal) by push_cast; rfl,
        EReal.coe_le_coe_iff]
      have hval : Example_6_4_7 ((n:ℤ) + 1) = 1 + (10:ℝ) ^ (-(n:ℤ) - 2) := by
        simp [show 0 ≤ (n:ℤ) + 1 by omega, show ((n:ℤ) + 1).toNat = n + 1 by omega, heven1.neg_one_pow]
        ring_nf
      rw [hval]

example : Example_6_4_7.limsup = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have hex : ∃ ε : ℝ, 0 < ε ∧ ((1 + ε : ℝ) : EReal) < Example_6_4_7.limsup := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def Example_6_4_7.limsup
      · rw [←hr] at h ⊢
        rw [show (1:EReal) = ((1:ℝ):EReal) by rfl, EReal.coe_lt_coe_iff] at h
        refine ⟨(r - 1) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · refine ⟨1, by norm_num, ?_⟩
        rw [htop]; exact EReal.coe_lt_top _
      · rw [hbot] at h
        exact absurd h (not_lt_of_ge bot_le)
    obtain ⟨ε, hε, hlt⟩ := hex
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hupper_le : Example_6_4_7.upperseq K ≤ ((1 + ε : ℝ) : EReal) := by
      apply Sequence.sup_le_upper
      intro k hk
      have hkK : (K:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkK, EReal.coe_le_coe_iff]
      simp [hk0]
      have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
      rw [abs_le] at hpow
      have h1 : (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) ≤ 1 * (1 + (10:ℝ) ^ (-k - 1)) :=
        mul_le_mul_of_nonneg_right hpow.2 (by positivity)
      rw [one_mul] at h1
      have hpow_le : (K + 1 : ℕ) ≤ 10 ^ (K + 1) := by
        have := Nat.lt_pow_self (a := 10) (n := K + 1) (by norm_num); omega
      have h2 : (10:ℝ) ^ (-k - 1) ≤ ε := calc
        (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(K:ℤ) - 1) := by
          apply zpow_le_zpow_right₀ (by norm_num); omega
        _ = ((10:ℝ) ^ (K + 1))⁻¹ := by
          rw [show -(K:ℤ) - 1 = -((K + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by gcongr; exact_mod_cast hpow_le
        _ = 1 / ((K:ℝ) + 1) := by push_cast; rw [one_div]
        _ ≤ ε := le_of_lt hK
      linarith
    have hlim_le : Example_6_4_7.limsup ≤ Example_6_4_7.upperseq K := by
      apply sInf_le; exact ⟨K, by simp, rfl⟩
    exact absurd (lt_of_le_of_lt (hlim_le.trans hupper_le) hlt) (lt_irrefl _)
  · apply le_sInf
    rintro x ⟨N, hN, rfl⟩
    have hN0 : 0 ≤ N := by simp at hN; exact hN
    have heven : Even (2 * N.toNat) := ⟨N.toNat, by omega⟩
    have h2N : 2 * N ≥ (Example_6_4_7.from N).m := by simp [hN0]; omega
    have hle := Sequence.le_sup h2N
    rw [Sequence.from_eval _ (by omega : 2 * N ≥ N)] at hle
    have hpos : (0:ℝ) < (10:ℝ) ^ (-(2 * N) - 1) := by positivity
    have hval : (1:EReal) ≤ (Example_6_4_7 (2 * N) : EReal) := by
      rw [show (1:EReal) = ((1:ℝ):EReal) by rfl, EReal.coe_le_coe_iff]
      simp [show 0 ≤ 2 * N by omega, show (2 * N).toNat = 2 * N.toNat by omega, heven.neg_one_pow]
      positivity
    exact hval.trans hle

example (n:ℕ) :
    Example_6_4_7.lowerseq n
    = if Even n then -(1 + (10:ℝ)^(-(n:ℤ)-2)) else -(1 + (10:ℝ)^(-(n:ℤ)-1)) := by
  -- [Exercise solution]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · have hn1 : (n:ℤ) + 1 ≥ (Example_6_4_7.from n).m := by simp
      have hle := Sequence.ge_inf hn1
      rw [Sequence.from_eval _ (by omega : (n:ℤ) + 1 ≥ n)] at hle
      dsimp [Sequence.lowerseq]
      refine le_trans hle ?_
      rw [show -((1:EReal) + ((10:ℝ)^(-(n:ℤ)-2) : ℝ)) = ((-(1 + (10:ℝ)^(-(n:ℤ)-2)) : ℝ) : EReal) by push_cast; rfl,
        EReal.coe_le_coe_iff]
      have hodd1 : Odd (n + 1) := Even.add_one hn
      have hval : Example_6_4_7 ((n:ℤ) + 1) = -(1 + (10:ℝ) ^ (-(n:ℤ) - 2)) := by
        simp [show 0 ≤ (n:ℤ) + 1 by omega, show ((n:ℤ) + 1).toNat = n + 1 by omega, hodd1.neg_one_pow]
        ring_nf
      rw [hval]
    · apply Sequence.inf_ge_lower
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [hn.neg_one_pow]
        have hpos1 : (0:ℝ) < (10:ℝ) ^ (-(n:ℤ) - 1) := by positivity
        have hpos2 : (0:ℝ) < (10:ℝ) ^ (-(n:ℤ) - 2) := by positivity
        linarith
      · have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
        rw [abs_le] at hpow
        have h1 : (-1:ℝ) * (1 + (10:ℝ) ^ (-k - 1)) ≤ (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) :=
          mul_le_mul_of_nonneg_right hpow.1 (by positivity)
        have h2 : (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(n:ℤ) - 2) := by
          apply zpow_le_zpow_right₀ (by norm_num); omega
        linarith
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · have hn' : (n:ℤ) ≥ (Example_6_4_7.from n).m := by simp
      have hle := Sequence.ge_inf hn'
      have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      rw [Sequence.from_eval _ (le_refl (n:ℤ))] at hle
      dsimp [Sequence.lowerseq]
      refine le_trans hle ?_
      rw [show -((1:EReal) + ((10:ℝ)^(-(n:ℤ)-1) : ℝ)) = ((-(1 + (10:ℝ)^(-(n:ℤ)-1)) : ℝ) : EReal) by push_cast; rfl,
        EReal.coe_le_coe_iff]
      simp [hodd.neg_one_pow]
    · apply Sequence.inf_ge_lower
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
      rw [abs_le] at hpow
      have h1 : (-1:ℝ) * (1 + (10:ℝ) ^ (-k - 1)) ≤ (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) :=
        mul_le_mul_of_nonneg_right hpow.1 (by positivity)
      have h2 : (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(n:ℤ) - 1) := by
        apply zpow_le_zpow_right₀ (by norm_num); omega
      linarith

example : Example_6_4_7.liminf = -1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨N, hN, rfl⟩
    have hN0 : 0 ≤ N := by simp at hN; exact hN
    have hodd : Odd (2 * N.toNat + 1) := ⟨N.toNat, rfl⟩
    have h2N1 : 2 * N + 1 ≥ (Example_6_4_7.from N).m := by simp [hN0]; omega
    have hle := Sequence.ge_inf h2N1
    rw [Sequence.from_eval _ (by omega : 2 * N + 1 ≥ N)] at hle
    have hpos : (0:ℝ) < (10:ℝ) ^ (-(2 * N + 1) - 1) := by positivity
    have hval : (Example_6_4_7 (2 * N + 1) : EReal) ≤ (-1:EReal) := by
      rw [show (-1:EReal) = ((-1:ℝ):EReal) by rfl, EReal.coe_le_coe_iff]
      simp [show 0 ≤ 2 * N + 1 by omega, show (2 * N + 1).toNat = 2 * N.toNat + 1 by omega, hodd.neg_one_pow]
      positivity
    exact hle.trans hval
  · by_contra h
    rw [not_le] at h
    have hex : ∃ ε : ℝ, 0 < ε ∧ Example_6_4_7.liminf < ((-1 - ε : ℝ) : EReal) := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def Example_6_4_7.liminf
      · rw [←hr] at h ⊢
        rw [show (-1:EReal) = ((-1:ℝ):EReal) by rfl, EReal.coe_lt_coe_iff] at h
        refine ⟨(-1 - r) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · rw [htop] at h
        exact absurd h (not_lt_of_ge le_top)
      · refine ⟨1, by norm_num, ?_⟩
        rw [hbot]; exact EReal.bot_lt_coe _
    obtain ⟨ε, hε, hlt⟩ := hex
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hlower_ge : ((-1 - ε : ℝ) : EReal) ≤ Example_6_4_7.lowerseq K := by
      apply Sequence.inf_ge_lower
      intro k hk
      have hkK : (K:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkK, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      have hpow : |(-1:ℝ) ^ k.toNat| ≤ 1 := by simp
      rw [abs_le] at hpow
      have h1 : (-1:ℝ) * (1 + (10:ℝ) ^ (-k - 1)) ≤ (-1:ℝ) ^ k.toNat * (1 + (10:ℝ) ^ (-k - 1)) :=
        mul_le_mul_of_nonneg_right hpow.1 (by positivity)
      have hpow_le : (K + 1 : ℕ) ≤ 10 ^ (K + 1) := by
        have := Nat.lt_pow_self (a := 10) (n := K + 1) (by norm_num); omega
      have h2 : (10:ℝ) ^ (-k - 1) ≤ ε := calc
        (10:ℝ) ^ (-k - 1) ≤ (10:ℝ) ^ (-(K:ℤ) - 1) := by
          apply zpow_le_zpow_right₀ (by norm_num); omega
        _ = ((10:ℝ) ^ (K + 1))⁻¹ := by
          rw [show -(K:ℤ) - 1 = -((K + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by gcongr; exact_mod_cast hpow_le
        _ = 1 / ((K:ℝ) + 1) := by push_cast; rw [one_div]
        _ ≤ ε := le_of_lt hK
      linarith
    have hle_lim : Example_6_4_7.lowerseq K ≤ Example_6_4_7.liminf := by
      apply le_sSup; exact ⟨K, by simp, rfl⟩
    exact absurd (lt_of_lt_of_le hlt (hlower_ge.trans hle_lim)) (lt_irrefl _)

example : Example_6_4_7.sup = (1.1:ℝ) := by
  -- [Exercise solution]
  apply le_antisymm
  · apply Sequence.sup_le_upper
    intro n hn
    have hn0 : 0 ≤ n := by simp at hn; exact hn
    rw [EReal.coe_le_coe_iff]
    simp [hn0]
    have hpow : |(-1:ℝ) ^ n.toNat| ≤ 1 := by simp
    rw [abs_le] at hpow
    have h1 : (-1:ℝ) ^ n.toNat * (1 + (10:ℝ) ^ (-n - 1)) ≤ 1 * (1 + (10:ℝ) ^ (-n - 1)) :=
      mul_le_mul_of_nonneg_right hpow.2 (by positivity)
    have h2 : (10:ℝ) ^ (-n - 1) ≤ (10:ℝ) ^ (-1:ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num); omega
    norm_num at h2
    linarith
  · have h0 : (0:ℤ) ≥ Example_6_4_7.m := by simp
    have hle := Sequence.le_sup h0
    simpa [show (1.1:ℝ) = 1 + (10:ℝ)^(-1:ℤ) by norm_num] using hle

example : Example_6_4_7.inf = (-1.01:ℝ) := by
  -- [Exercise solution]
  apply le_antisymm
  · have h1 : (1:ℤ) ≥ Example_6_4_7.m := by simp
    have hle := Sequence.ge_inf h1
    simpa [show (-1.01:ℝ) = -(1 + (10:ℝ)^(-2:ℤ)) by norm_num] using hle
  · apply Sequence.inf_ge_lower
    intro n hn
    have hn0 : 0 ≤ n := by simp at hn; exact hn
    rw [ge_iff_le, EReal.coe_le_coe_iff]
    simp [hn0]
    rcases eq_or_lt_of_le hn0 with rfl | hn1
    · norm_num
    · have hpow : |(-1:ℝ) ^ n.toNat| ≤ 1 := by simp
      rw [abs_le] at hpow
      have h1 : (-1:ℝ) * (1 + (10:ℝ) ^ (-n - 1)) ≤ (-1:ℝ) ^ n.toNat * (1 + (10:ℝ) ^ (-n - 1)) :=
        mul_le_mul_of_nonneg_right hpow.1 (by positivity)
      have h2 : (10:ℝ) ^ (-n - 1) ≤ (10:ℝ) ^ (-2:ℤ) := by
        apply zpow_le_zpow_right₀ (by norm_num); omega
      norm_num at h2
      linarith

noncomputable abbrev Example_6_4_8 : Sequence := (fun (n:ℕ) ↦ if Even n then (n+1:ℝ) else -(n:ℝ)-1)

example (n:ℕ) : Example_6_4_8.upperseq n = ⊤ := by
  -- [Exercise solution]
  dsimp [Sequence.upperseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_8.from n).sup
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt M
    set k : ℕ := 2 * max n K
    have hk_ge : (k:ℤ) ≥ (Example_6_4_8.from n).m := by simp; omega
    have hle := Sequence.le_sup hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ n), Sequence.eval_coe, ←hM, EReal.coe_le_coe_iff] at hle
    have heven : Even k := ⟨max n K, by omega⟩
    simp [heven] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    linarith
  · exact htop
  · exfalso
    have hn' : (n:ℤ) ≥ (Example_6_4_8.from n).m := by simp
    have hle := Sequence.le_sup hn'
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

example : Example_6_4_8.limsup = ⊤ := by
  -- [Exercise solution]
  rw [eq_top_iff]
  apply le_sInf
  rintro x ⟨N, hN, rfl⟩
  have hN0 : 0 ≤ N := by simp at hN; exact hN
  lift N to ℕ using hN0
  dsimp [Sequence.upperseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_8.from N).sup
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt M
    set k : ℕ := 2 * max N K
    have hk_ge : (k:ℤ) ≥ (Example_6_4_8.from N).m := by simp; omega
    have hle := Sequence.le_sup hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ N), Sequence.eval_coe, ←hM, EReal.coe_le_coe_iff] at hle
    have heven : Even k := ⟨max N K, by omega⟩
    simp [heven] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    linarith
  · rw [htop]
  · exfalso
    have hN' : (N:ℤ) ≥ (Example_6_4_8.from N).m := by simp
    have hle := Sequence.le_sup hN'
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

example (n:ℕ) : Example_6_4_8.lowerseq n = ⊥ := by
  -- [Exercise solution]
  dsimp [Sequence.lowerseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_8.from n).inf
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt (-M)
    set k : ℕ := 2 * max n K + 1
    have hk_ge : (k:ℤ) ≥ (Example_6_4_8.from n).m := by simp; omega
    have hle := Sequence.ge_inf hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ n), Sequence.eval_coe, ←hM, ge_iff_le, EReal.coe_le_coe_iff] at hle
    have hnot_even : ¬ Even k := Nat.not_even_iff_odd.mpr ⟨max n K, rfl⟩
    simp [hnot_even] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    linarith
  · exfalso
    have hn' : (n:ℤ) ≥ (Example_6_4_8.from n).m := by simp
    have hle := Sequence.ge_inf hn'
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  · exact hbot

example : Example_6_4_8.liminf = ⊥ := by
  -- [Exercise solution]
  rw [eq_bot_iff]
  apply sSup_le
  rintro x ⟨N, hN, rfl⟩
  have hN0 : 0 ≤ N := by simp at hN; exact hN
  lift N to ℕ using hN0
  dsimp [Sequence.lowerseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_8.from N).inf
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt (-M)
    set k : ℕ := 2 * max N K + 1
    have hk_ge : (k:ℤ) ≥ (Example_6_4_8.from N).m := by simp; omega
    have hle := Sequence.ge_inf hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ N), Sequence.eval_coe, ←hM, ge_iff_le, EReal.coe_le_coe_iff] at hle
    have hnot_even : ¬ Even k := Nat.not_even_iff_odd.mpr ⟨max N K, rfl⟩
    simp [hnot_even] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    linarith
  · exfalso
    have hN' : (N:ℤ) ≥ (Example_6_4_8.from N).m := by simp
    have hle := Sequence.ge_inf hN'
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  · rw [hbot]

noncomputable abbrev Example_6_4_9 : Sequence :=
  (fun (n:ℕ) ↦ if Even n then (n+1:ℝ)⁻¹ else -(n+1:ℝ)⁻¹)

example (n:ℕ) : Example_6_4_9.upperseq n = if Even n then (n+1:ℝ)⁻¹ else (n+2:ℝ)⁻¹ := by
  -- [Exercise solution]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · apply Sequence.sup_le_upper
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, EReal.coe_le_coe_iff]
      simp [hk0]
      by_cases hk_even : Even k.toNat
      · simp [hk_even]
        gcongr
        omega
      · simp [hk_even]
        have hpos1 : (0:ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        have hpos2 : (0:ℝ) ≤ (k.toNat + 1 : ℝ)⁻¹ := by positivity
        linarith
    · have hn' : (n:ℤ) ≥ (Example_6_4_9.from n).m := by simp
      have hle := Sequence.le_sup hn'
      simpa [Sequence.from_eval _ (le_refl (n:ℤ)), hn] using hle
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · apply Sequence.sup_le_upper
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, EReal.coe_le_coe_iff]
      simp [hk0]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [hn]
        have hpos1 : (0:ℝ) ≤ (n + 2 : ℝ)⁻¹ := by positivity
        have hpos2 : (0:ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        linarith
      · by_cases hk_even : Even k.toNat
        · simp [hk_even]
          apply inv_anti₀ (by positivity)
          exact_mod_cast (show n + 2 ≤ k.toNat + 1 by omega)
        · simp [hk_even]
          have hpos1 : (0:ℝ) ≤ (n + 2 : ℝ)⁻¹ := by positivity
          have hpos2 : (0:ℝ) ≤ (k.toNat + 1 : ℝ)⁻¹ := by positivity
          linarith
    · have hn1 : (n:ℤ) + 1 ≥ (Example_6_4_9.from n).m := by simp
      have hle := Sequence.le_sup hn1
      rw [Sequence.from_eval _ (by omega : (n:ℤ) + 1 ≥ n)] at hle
      have heven1 : Even (n + 1) := Nat.even_add_one.mpr hn
      dsimp [Sequence.upperseq]
      refine le_trans ?_ hle
      rw [EReal.coe_le_coe_iff]
      simp [show 0 ≤ (n:ℤ) + 1 by omega, show ((n:ℤ) + 1).toNat = n + 1 by omega, heven1]
      ring_nf; rfl

example : Example_6_4_9.limsup = 0 := by
  -- [Exercise solution]
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have hex : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < Example_6_4_9.limsup := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def Example_6_4_9.limsup
      · rw [←hr] at h ⊢
        rw [show (0:EReal) = ((0:ℝ):EReal) by rfl, EReal.coe_lt_coe_iff] at h
        refine ⟨r / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · refine ⟨1, by norm_num, ?_⟩
        rw [htop]; exact EReal.coe_lt_top _
      · rw [hbot] at h
        exact absurd h (not_lt_of_ge bot_le)
    obtain ⟨ε, hε, hlt⟩ := hex
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hupper_le : Example_6_4_9.upperseq K ≤ (ε : EReal) := by
      apply Sequence.sup_le_upper
      intro k hk
      have hkK : (K:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkK, EReal.coe_le_coe_iff]
      simp [hk0]
      have hle_eps : ((K:ℝ) + 1)⁻¹ ≤ ε := by
        rw [←one_div]; exact le_of_lt hK
      by_cases hk_even : Even k.toNat
      · simp [hk_even]
        calc
          ((k.toNat : ℝ) + 1)⁻¹ ≤ ((K:ℝ) + 1)⁻¹ := by
            gcongr; exact_mod_cast (show K ≤ k.toNat by omega)
          _ ≤ ε := hle_eps
      · simp [hk_even]
        have hpos : (0:ℝ) ≤ ((k.toNat : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hlim_le : Example_6_4_9.limsup ≤ Example_6_4_9.upperseq K := by
      apply sInf_le; exact ⟨K, by simp, rfl⟩
    exact absurd (lt_of_le_of_lt (hlim_le.trans hupper_le) hlt) (lt_irrefl _)
  · apply le_sInf
    rintro x ⟨N, hN, rfl⟩
    have hN0 : 0 ≤ N := by simp at hN; exact hN
    have heven : Even (2 * N.toNat) := ⟨N.toNat, by omega⟩
    have h2N : 2 * N ≥ (Example_6_4_9.from N).m := by simp [hN0]; omega
    have hle := Sequence.le_sup h2N
    rw [Sequence.from_eval _ (by omega : 2 * N ≥ N)] at hle
    have hval : (0:EReal) ≤ (Example_6_4_9 (2 * N) : EReal) := by
      rw [show (0:EReal) = ((0:ℝ):EReal) by rfl, EReal.coe_le_coe_iff]
      simp [show 0 ≤ 2 * N by omega, show (2 * N).toNat = 2 * N.toNat by omega, heven]
      positivity
    exact hval.trans hle

example (n:ℕ) : Example_6_4_9.lowerseq n = if Even n then -(n+2:ℝ)⁻¹ else -(n+1:ℝ)⁻¹ := by
  -- [Exercise solution]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · have hn1 : (n:ℤ) + 1 ≥ (Example_6_4_9.from n).m := by simp
      have hle := Sequence.ge_inf hn1
      rw [Sequence.from_eval _ (by omega : (n:ℤ) + 1 ≥ n)] at hle
      have hodd1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr (Even.add_one hn)
      dsimp [Sequence.lowerseq]
      refine le_trans hle ?_
      rw [←EReal.coe_neg, EReal.coe_le_coe_iff]
      simp [show 0 ≤ (n:ℤ) + 1 by omega, show ((n:ℤ) + 1).toNat = n + 1 by omega, hodd1]
      ring_nf; rfl
    · apply Sequence.inf_ge_lower
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [hn]
        have hpos1 : (0:ℝ) ≤ (n + 2 : ℝ)⁻¹ := by positivity
        have hpos2 : (0:ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        linarith
      · by_cases hk_even : Even k.toNat
        · simp [hk_even]
          have hpos1 : (0:ℝ) ≤ (n + 2 : ℝ)⁻¹ := by positivity
          have hpos2 : (0:ℝ) ≤ (k.toNat + 1 : ℝ)⁻¹ := by positivity
          linarith
        · simp [hk_even]
          apply inv_anti₀ (by positivity)
          exact_mod_cast (show n + 2 ≤ k.toNat + 1 by omega)
  · simp only [hn, ↓reduceIte]
    apply le_antisymm
    · have hn' : (n:ℤ) ≥ (Example_6_4_9.from n).m := by simp
      have hle := Sequence.ge_inf hn'
      simpa [Sequence.from_eval _ (le_refl (n:ℤ)), hn] using hle
    · apply Sequence.inf_ge_lower
      intro k hk
      have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkn, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      by_cases hk_even : Even k.toNat
      · simp [hk_even]
        have hpos1 : (0:ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        have hpos2 : (0:ℝ) ≤ (k.toNat + 1 : ℝ)⁻¹ := by positivity
        linarith
      · simp [hk_even]
        gcongr
        omega

example : Example_6_4_9.liminf = 0 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨N, hN, rfl⟩
    have hN0 : 0 ≤ N := by simp at hN; exact hN
    have hnot_even : ¬ Even (2 * N.toNat + 1) := Nat.not_even_iff_odd.mpr ⟨N.toNat, rfl⟩
    have h2N1 : 2 * N + 1 ≥ (Example_6_4_9.from N).m := by simp [hN0]; omega
    have hle := Sequence.ge_inf h2N1
    rw [Sequence.from_eval _ (by omega : 2 * N + 1 ≥ N)] at hle
    have hval : (Example_6_4_9 (2 * N + 1) : EReal) ≤ (0:EReal) := by
      rw [show (0:EReal) = ((0:ℝ):EReal) by rfl, EReal.coe_le_coe_iff]
      simp [show 0 ≤ 2 * N + 1 by omega, show (2 * N + 1).toNat = 2 * N.toNat + 1 by omega, hnot_even]
      positivity
    exact hle.trans hval
  · by_contra h
    rw [not_le] at h
    have hex : ∃ ε : ℝ, 0 < ε ∧ Example_6_4_9.liminf < ((-ε : ℝ) : EReal) := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def Example_6_4_9.liminf
      · rw [←hr] at h ⊢
        rw [show (0:EReal) = ((0:ℝ):EReal) by rfl, EReal.coe_lt_coe_iff] at h
        refine ⟨-r / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · rw [htop] at h
        exact absurd h (not_lt_of_ge le_top)
      · refine ⟨1, by norm_num, ?_⟩
        rw [hbot]; exact EReal.bot_lt_coe _
    obtain ⟨ε, hε, hlt⟩ := hex
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    have hlower_ge : ((-ε : ℝ) : EReal) ≤ Example_6_4_9.lowerseq K := by
      apply Sequence.inf_ge_lower
      intro k hk
      have hkK : (K:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkK, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      have hle_eps : ((K:ℝ) + 1)⁻¹ ≤ ε := by
        rw [←one_div]; exact le_of_lt hK
      by_cases hk_even : Even k.toNat
      · simp [hk_even]
        have hpos : (0:ℝ) ≤ ((k.toNat : ℝ) + 1)⁻¹ := by positivity
        linarith
      · simp [hk_even]
        have h1 : ((k.toNat : ℝ) + 1)⁻¹ ≤ ((K:ℝ) + 1)⁻¹ := by
          gcongr; exact_mod_cast (show K ≤ k.toNat by omega)
        linarith
    have hle_lim : Example_6_4_9.lowerseq K ≤ Example_6_4_9.liminf := by
      apply le_sSup; exact ⟨K, by simp, rfl⟩
    exact absurd (lt_of_lt_of_le hlt (hlower_ge.trans hle_lim)) (lt_irrefl _)

noncomputable abbrev Example_6_4_10 : Sequence := (fun (n:ℕ) ↦ (n+1:ℝ))

example (n:ℕ) : Example_6_4_10.upperseq n = ⊤ := by
  -- [Exercise solution]
  dsimp [Sequence.upperseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_10.from n).sup
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt M
    set k : ℕ := max n K
    have hk_ge : (k:ℤ) ≥ (Example_6_4_10.from n).m := by simp; omega
    have hle := Sequence.le_sup hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ n), Sequence.eval_coe, ←hM, EReal.coe_le_coe_iff] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast le_max_right n K
    linarith
  · exact htop
  · exfalso
    have hn' : (n:ℤ) ≥ (Example_6_4_10.from n).m := by simp
    have hle := Sequence.le_sup hn'
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

example : Example_6_4_10.limsup = ⊤ := by
  -- [Exercise solution]
  rw [eq_top_iff]
  apply le_sInf
  rintro x ⟨N, hN, rfl⟩
  have hN0 : 0 ≤ N := by simp at hN; exact hN
  lift N to ℕ using hN0
  dsimp [Sequence.upperseq]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def (Example_6_4_10.from N).sup
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt M
    set k : ℕ := max N K
    have hk_ge : (k:ℤ) ≥ (Example_6_4_10.from N).m := by simp; omega
    have hle := Sequence.le_sup hk_ge
    rw [Sequence.from_eval _ (by omega : (k:ℤ) ≥ N), Sequence.eval_coe, ←hM, EReal.coe_le_coe_iff] at hle
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast le_max_right N K
    linarith
  · rw [htop]
  · exfalso
    have hN' : (N:ℤ) ≥ (Example_6_4_10.from N).m := by simp
    have hle := Sequence.le_sup hN'
    rw [hbot] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

example (n:ℕ) : Example_6_4_10.lowerseq n = n+1 := by
  -- [Exercise solution]
  apply le_antisymm
  · have hn' : (n:ℤ) ≥ (Example_6_4_10.from n).m := by simp
    have hle := Sequence.ge_inf hn'
    simpa [Sequence.from_eval _ (le_refl (n:ℤ))] using hle
  · apply Sequence.inf_ge_lower
    intro k hk
    have hkn : (n:ℤ) ≤ k := by simp at hk; exact hk
    have hk0 : 0 ≤ k := by omega
    rw [Sequence.from_eval _ hkn, show (n:EReal) + 1 = ((n + 1 : ℝ) : EReal) by norm_cast,
      ge_iff_le, EReal.coe_le_coe_iff]
    simp [hk0]
    have : (n:ℝ) ≤ k.toNat := by exact_mod_cast (show n ≤ k.toNat by omega)
    linarith

example : Example_6_4_10.liminf = ⊤ := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ | htop | hbot := EReal.def Example_6_4_10.liminf
  · exfalso
    obtain ⟨K, hK⟩ := exists_nat_gt M
    have hle_lim : Example_6_4_10.lowerseq K ≤ Example_6_4_10.liminf := by
      apply le_sSup; exact ⟨K, by simp, rfl⟩
    have hge : ((K + 1 : ℝ) : EReal) ≤ Example_6_4_10.lowerseq K := by
      apply Sequence.inf_ge_lower
      intro k hk
      have hkK : (K:ℤ) ≤ k := by simp at hk; exact hk
      have hk0 : 0 ≤ k := by omega
      rw [Sequence.from_eval _ hkK, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
      have : (K:ℝ) ≤ k.toNat := by exact_mod_cast (show K ≤ k.toNat by omega)
      linarith
    have hlt := hge.trans hle_lim
    rw [←hM, EReal.coe_le_coe_iff] at hlt
    linarith
  · exact htop
  · exfalso
    have hle_lim : Example_6_4_10.lowerseq 0 ≤ Example_6_4_10.liminf := by
      apply le_sSup; exact ⟨0, by simp, rfl⟩
    have hge : (1 : EReal) ≤ Example_6_4_10.lowerseq 0 := by
      apply Sequence.inf_ge_lower
      intro k hk
      have hk0 : 0 ≤ k := by simp at hk; exact hk
      rw [Sequence.from_eval _ hk0, show (1:EReal) = ((1:ℝ):EReal) by rfl, ge_iff_le, EReal.coe_le_coe_iff]
      simp [hk0]
    have hbot' := hge.trans hle_lim
    rw [hbot] at hbot'
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hbot')

/-- Proposition 6.4.12(a) -/
theorem Sequence.gt_limsup_bounds {a:Sequence} {x:EReal} (h: x > a.limsup) :
    ∃ N ≥ a.m, ∀ n ≥ N, a n < x := by
  -- This proof is written to follow the structure of the original text.
  simp only [limsup, sInf_lt_iff] at h
  obtain ⟨y, hy, ha⟩ := h
  obtain ⟨N, hN, hNy⟩ := hy
  rw [hNy] at ha; use N
  simp [hN, upperseq] at ha ⊢; intro n _
  have hn' : n ≥ (a.from N).m := by grind
  convert lt_of_le_of_lt ((a.from N).le_sup hn') ha using 1
  grind

/-- Proposition 6.4.12(a') -/
theorem Sequence.lt_liminf_bounds {a:Sequence} {y:EReal} (h: y < a.liminf) :
    ∃ N ≥ a.m, ∀ n ≥ N, a n > y := by
  -- [Exercise solution]
  simp only [liminf, lt_sSup_iff] at h
  obtain ⟨z, hz, ha⟩ := h
  obtain ⟨N, hN, hNz⟩ := hz
  rw [hNz] at ha
  refine ⟨N, hN, ?_⟩
  intro n hn
  have hn' : n ≥ (a.from N).m := by simp [hN, hn]
  have hge := (a.from N).ge_inf hn'
  rw [Sequence.from_eval _ hn] at hge
  exact lt_of_lt_of_le ha hge

/-- Proposition 6.4.12(b) -/
theorem Sequence.lt_limsup_bounds {a:Sequence} {x:EReal} (h: x < a.limsup) {N:ℤ} (hN: N ≥ a.m) :
    ∃ n ≥ N, a n > x := by
  -- This proof is written to follow the structure of the original text.
  have hx : x < a.upperseq N := by apply lt_of_lt_of_le h (sInf_le _); simp; use N
  obtain ⟨n, hn, hxn, _⟩ := exists_between_lt_sup hx
  grind

/-- Proposition 6.4.12(b') -/
theorem Sequence.gt_liminf_bounds {a:Sequence} {x:EReal} (h: x > a.liminf) {N:ℤ} (hN: N ≥ a.m) :
    ∃ n ≥ N, a n < x := by
  -- [Exercise solution]
  have hx : a.lowerseq N < x := by
    apply lt_of_le_of_lt (le_sSup _) h
    exact ⟨N, hN, rfl⟩
  obtain ⟨n, hn, hxn, _⟩ := exists_between_gt_inf hx
  have hn' : n ≥ N := by simp [hN] at hn; exact hn
  rw [a.from_eval hn'] at hxn
  exact ⟨n, hn', hxn⟩

/-- Proposition 6.4.12(c) / Exercise 6.4.3 -/
theorem Sequence.inf_le_liminf (a:Sequence) : a.inf ≤ a.liminf := by
  -- [Exercise solution]
  refine le_trans ?_ (le_sSup ⟨a.m, le_refl _, rfl⟩)
  apply Sequence.inf_ge_lower
  intro n hn
  have hn' : n ≥ a.m := by simp at hn; exact hn
  rw [a.from_eval hn']
  exact a.ge_inf hn'

/-- Proposition 6.4.12(c') / Exercise 6.4.3 -/
theorem Sequence.liminf_le_limsup (a:Sequence) : a.liminf ≤ a.limsup := by
  -- [Exercise solution]
  apply sSup_le
  rintro x ⟨N, hN, rfl⟩
  apply le_sInf
  rintro y ⟨M, hM, rfl⟩
  set k : ℤ := max N M
  have hkN : k ≥ N := le_max_left N M
  have hkM : k ≥ M := le_max_right N M
  have h1 : a.lowerseq N ≤ a k := by
    have hk' : k ≥ (a.from N).m := by simp [hN, hkN]
    have hge := (a.from N).ge_inf hk'
    rwa [a.from_eval hkN] at hge
  have h2 : (a k : EReal) ≤ a.upperseq M := by
    have hk' : k ≥ (a.from M).m := by simp [hM, hkM]
    have hle := (a.from M).le_sup hk'
    rwa [a.from_eval hkM] at hle
  exact h1.trans h2

/-- Proposition 6.4.12(c'') / Exercise 6.4.3 -/
theorem Sequence.limsup_le_sup (a:Sequence) : a.limsup ≤ a.sup := by
  -- [Exercise solution]
  refine le_trans (sInf_le ⟨a.m, le_refl _, rfl⟩) ?_
  apply Sequence.sup_le_upper
  intro n hn
  have hn' : n ≥ a.m := by simp at hn; exact hn
  rw [a.from_eval hn']
  exact a.le_sup hn'

/-- Proposition 6.4.12(d) / Exercise 6.4.3 -/
theorem Sequence.limit_point_between_liminf_limsup {a:Sequence} {c:ℝ} (h: a.LimitPoint c) :
  a.liminf ≤ c ∧ c ≤ a.limsup := by
  -- [Exercise solution]
  rw [limit_point_def] at h
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hex : ∃ ε : ℝ, 0 < ε ∧ ((c + ε : ℝ) : EReal) < a.liminf := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def a.liminf
      · rw [←hr] at hlt ⊢
        rw [EReal.coe_lt_coe_iff] at hlt
        refine ⟨(r - c) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · refine ⟨1, by norm_num, ?_⟩
        rw [htop]; exact EReal.coe_lt_top _
      · rw [hbot] at hlt
        exact absurd hlt (not_lt_of_ge bot_le)
    obtain ⟨ε, hε, hlim⟩ := hex
    obtain ⟨N, hN, hbound⟩ := a.lt_liminf_bounds hlim
    obtain ⟨n, hn, hclose⟩ := h (ε / 2) (by linarith) N hN
    have hgt := hbound n hn
    rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hgt
    rw [abs_le] at hclose
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have hex : ∃ ε : ℝ, 0 < ε ∧ a.limsup < ((c - ε : ℝ) : EReal) := by
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def a.limsup
      · rw [←hr] at hlt ⊢
        rw [EReal.coe_lt_coe_iff] at hlt
        refine ⟨(c - r) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      · rw [htop] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
      · refine ⟨1, by norm_num, ?_⟩
        rw [hbot]; exact EReal.bot_lt_coe _
    obtain ⟨ε, hε, hlim⟩ := hex
    obtain ⟨N, hN, hbound⟩ := a.gt_limsup_bounds hlim
    obtain ⟨n, hn, hclose⟩ := h (ε / 2) (by linarith) N hN
    have hlt' := hbound n hn
    rw [EReal.coe_lt_coe_iff] at hlt'
    rw [abs_le] at hclose
    linarith

/-- Proposition 6.4.12(e) / Exercise 6.4.3 -/
theorem Sequence.limit_point_of_limsup {a:Sequence} {L_plus:ℝ} (h: a.limsup = L_plus) :
    a.LimitPoint L_plus := by
  -- [Exercise solution]
  rw [limit_point_def]
  intro ε hε N hN
  have hup : a.limsup < ((L_plus + ε : ℝ) : EReal) := by
    rw [h, EReal.coe_lt_coe_iff]; linarith
  have hlow : ((L_plus - ε : ℝ) : EReal) < a.limsup := by
    rw [h, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨N₁, hN₁, hbound₁⟩ := a.gt_limsup_bounds hup
  obtain ⟨n, hn, hbound₂⟩ := a.lt_limsup_bounds hlow (le_trans hN (le_max_left N N₁)) (N := max N N₁)
  refine ⟨n, le_trans (le_max_left N N₁) hn, ?_⟩
  have hn₁ : n ≥ N₁ := le_trans (le_max_right N N₁) hn
  have h1 := hbound₁ n hn₁
  rw [EReal.coe_lt_coe_iff] at h1
  rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hbound₂
  rw [abs_le]
  constructor <;> linarith

/-- Proposition 6.4.12(e') / Exercise 6.4.3 -/
theorem Sequence.limit_point_of_liminf {a:Sequence} {L_minus:ℝ} (h: a.liminf = L_minus) :
    a.LimitPoint L_minus := by
  -- [Exercise solution]
  rw [limit_point_def]
  intro ε hε N hN
  have hlow : ((L_minus - ε : ℝ) : EReal) < a.liminf := by
    rw [h, EReal.coe_lt_coe_iff]; linarith
  have hup : a.liminf < ((L_minus + ε : ℝ) : EReal) := by
    rw [h, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨N₁, hN₁, hbound₁⟩ := a.lt_liminf_bounds hlow
  obtain ⟨n, hn, hbound₂⟩ := a.gt_liminf_bounds hup (le_trans hN (le_max_left N N₁)) (N := max N N₁)
  refine ⟨n, le_trans (le_max_left N N₁) hn, ?_⟩
  have hn₁ : n ≥ N₁ := le_trans (le_max_right N N₁) hn
  have h1 := hbound₁ n hn₁
  rw [gt_iff_lt, EReal.coe_lt_coe_iff] at h1
  rw [EReal.coe_lt_coe_iff] at hbound₂
  rw [abs_le]
  constructor <;> linarith

/-- Proposition 6.4.12(f) / Exercise 6.4.3 -/
theorem Sequence.tendsTo_iff_eq_limsup_liminf {a:Sequence} (c:ℝ) :
  a.TendsTo c ↔ a.liminf = c ∧ a.limsup = c := by
  -- [Exercise solution]
  constructor
  · intro h
    rw [tendsTo_iff] at h
    have hlow : (c : EReal) ≤ a.liminf := by
      by_contra hlt
      rw [not_le] at hlt
      have hex : ∃ ε : ℝ, 0 < ε ∧ a.liminf < ((c - ε : ℝ) : EReal) := by
        obtain ⟨r, hr⟩ | htop | hbot := EReal.def a.liminf
        · rw [←hr] at hlt ⊢
          rw [EReal.coe_lt_coe_iff] at hlt
          refine ⟨(c - r) / 2, by linarith, ?_⟩
          rw [EReal.coe_lt_coe_iff]; linarith
        · rw [htop] at hlt
          exact absurd hlt (not_lt_of_ge le_top)
        · refine ⟨1, by norm_num, ?_⟩
          rw [hbot]; exact EReal.bot_lt_coe _
      obtain ⟨ε, hε, hlim⟩ := hex
      obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by linarith)
      set N : ℤ := max N₀ a.m
      have hge : ((c - ε : ℝ) : EReal) ≤ a.lowerseq N := by
        apply Sequence.inf_ge_lower
        intro n hn
        have hnN : n ≥ N := le_trans (le_max_right a.m N) hn
        rw [a.from_eval hnN, ge_iff_le, EReal.coe_le_coe_iff]
        have hclose := hN₀ n (le_trans (le_max_left _ _) hnN)
        rw [abs_le] at hclose
        linarith
      have hle_lim : a.lowerseq N ≤ a.liminf := le_sSup ⟨N, le_max_right _ _, rfl⟩
      exact absurd (lt_of_le_of_lt (hge.trans hle_lim) hlim) (lt_irrefl _)
    have hup : a.limsup ≤ (c : EReal) := by
      by_contra hlt
      rw [not_le] at hlt
      have hex : ∃ ε : ℝ, 0 < ε ∧ ((c + ε : ℝ) : EReal) < a.limsup := by
        obtain ⟨r, hr⟩ | htop | hbot := EReal.def a.limsup
        · rw [←hr] at hlt ⊢
          rw [EReal.coe_lt_coe_iff] at hlt
          refine ⟨(r - c) / 2, by linarith, ?_⟩
          rw [EReal.coe_lt_coe_iff]; linarith
        · refine ⟨1, by norm_num, ?_⟩
          rw [htop]; exact EReal.coe_lt_top _
        · rw [hbot] at hlt
          exact absurd hlt (not_lt_of_ge bot_le)
      obtain ⟨ε, hε, hlim⟩ := hex
      obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by linarith)
      set N : ℤ := max N₀ a.m
      have hle : a.upperseq N ≤ ((c + ε : ℝ) : EReal) := by
        apply Sequence.sup_le_upper
        intro n hn
        have hnN : n ≥ N := le_trans (le_max_right a.m N) hn
        rw [a.from_eval hnN, EReal.coe_le_coe_iff]
        have hclose := hN₀ n (le_trans (le_max_left _ _) hnN)
        rw [abs_le] at hclose
        linarith
      have hlim_le : a.limsup ≤ a.upperseq N := sInf_le ⟨N, le_max_right _ _, rfl⟩
      exact absurd (lt_of_le_of_lt (hlim_le.trans hle) hlim) (lt_irrefl _)
    have hmid := a.liminf_le_limsup
    exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩
  · rintro ⟨hinf, hsup⟩
    rw [tendsTo_iff]
    intro ε hε
    have hup : a.limsup < ((c + ε : ℝ) : EReal) := by
      rw [hsup, EReal.coe_lt_coe_iff]; linarith
    have hlow : ((c - ε : ℝ) : EReal) < a.liminf := by
      rw [hinf, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨N₁, _, hbound₁⟩ := a.gt_limsup_bounds hup
    obtain ⟨N₂, _, hbound₂⟩ := a.lt_liminf_bounds hlow
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have h1 := hbound₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hbound₂ n (le_trans (le_max_right _ _) hn)
    rw [EReal.coe_lt_coe_iff] at h1
    rw [gt_iff_lt, EReal.coe_lt_coe_iff] at h2
    rw [abs_le]
    constructor <;> linarith

/-- Lemma 6.4.13 (Comparison principle, sup) / Exercise 6.4.4 -/
theorem Sequence.sup_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.sup ≤ b.sup := by
  -- [Exercise solution]
  apply Sequence.sup_le_upper
  intro n hn
  exact le_trans (EReal.coe_le_coe_iff.mpr (hab n hn)) (b.le_sup (by omega))

/-- Lemma 6.4.13 (Comparison principle, inf) / Exercise 6.4.4 -/
theorem Sequence.inf_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.inf ≤ b.inf := by
  -- [Exercise solution]
  apply Sequence.inf_ge_lower
  intro n hn
  exact le_trans (a.ge_inf (by omega)) (EReal.coe_le_coe_iff.mpr (hab n (by omega)))

/-- Lemma 6.4.13 (Comparison principle, limsup) / Exercise 6.4.4 -/
theorem Sequence.limsup_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.limsup ≤ b.limsup := by
  -- [Exercise solution]
  apply le_sInf
  rintro y ⟨N, hN, rfl⟩
  refine le_trans (sInf_le ⟨N, by omega, rfl⟩) ?_
  apply Sequence.sup_mono (by simp [hm])
  intro n hn
  have hn' : n ≥ N := by simp at hn; exact hn.2
  rw [a.from_eval hn', b.from_eval hn']
  exact hab n (by omega)

/-- Lemma 6.4.13 (Comparison principle, liminf) / Exercise 6.4.4 -/
theorem Sequence.liminf_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.liminf ≤ b.liminf := by
  -- [Exercise solution]
  apply sSup_le
  rintro x ⟨N, hN, rfl⟩
  refine le_trans ?_ (le_sSup ⟨N, by omega, rfl⟩)
  apply Sequence.inf_mono (by simp [hm])
  intro n hn
  have hn' : n ≥ N := by simp at hn; exact hn.2
  rw [a.from_eval hn', b.from_eval hn']
  exact hab n (by omega)

/-- Corollary 6.4.14 (Squeeze test) / Exercise 6.4.5 -/
theorem Sequence.lim_of_between {a b c:Sequence} {L:ℝ} (hm: b.m = a.m ∧ c.m = a.m)
  (hab: ∀ n ≥ a.m, a n ≤ b n ∧ b n ≤ c n) (ha: a.TendsTo L) (hb: c.TendsTo L) :
    b.TendsTo L := by
  -- [Exercise solution]
  rw [tendsTo_iff_eq_limsup_liminf] at ha hb ⊢
  have hlow : (L : EReal) ≤ b.liminf := by
    rw [←ha.1]
    exact Sequence.liminf_mono hm.1.symm (fun n hn ↦ (hab n hn).1)
  have hup : b.limsup ≤ (L : EReal) := by
    rw [←hb.2]
    exact Sequence.limsup_mono (by omega) (fun n hn ↦ (hab n (by omega)).2)
  have hmid := b.liminf_le_limsup
  exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩

/-- Example 6.4.15 (a) -/
example : ((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  have hharm : ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).TendsTo 0 :=
    Sequence.lim_eq.mpr Sequence.lim_harmonic
  have hsmul := Sequence.tendsTo_smul 2 hharm
  rw [mul_zero, Sequence.smul_coe] at hsmul
  convert hsmul using 2
  ext n; ring

/-- Example 6.4.15 (b) -/
example : ((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  have hharm : ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).TendsTo 0 :=
    Sequence.lim_eq.mpr Sequence.lim_harmonic
  have hsmul := Sequence.tendsTo_smul (-2) hharm
  rw [mul_zero, Sequence.smul_coe] at hsmul
  convert hsmul using 2
  ext n; ring

/-- Example 6.4.15 (c) -/
example : ((fun (n:ℕ) ↦ (-1)^n/(n+1:ℝ) + 1 / (n+1)^2):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  have ha : ((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence).TendsTo 0 := by
    have hharm : ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).TendsTo 0 :=
      Sequence.lim_eq.mpr Sequence.lim_harmonic
    have hsmul := Sequence.tendsTo_smul (-2) hharm
    rw [mul_zero, Sequence.smul_coe] at hsmul
    convert hsmul using 2
    ext n; ring
  have hc : ((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence).TendsTo 0 := by
    have hharm : ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).TendsTo 0 :=
      Sequence.lim_eq.mpr Sequence.lim_harmonic
    have hsmul := Sequence.tendsTo_smul 2 hharm
    rw [mul_zero, Sequence.smul_coe] at hsmul
    convert hsmul using 2
    ext n; ring
  refine Sequence.lim_of_between (a := ((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence))
    (c := ((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence)) ⟨rfl, rfl⟩ ?_ ha hc
  intro n hn
  have hn0 : 0 ≤ n := by simp at hn; exact hn
  simp [hn0]
  have hpow : |(-1:ℝ) ^ n.toNat| ≤ 1 := by simp
  rw [abs_le] at hpow
  have hpos : (0:ℝ) < (n.toNat : ℝ) + 1 := by positivity
  have h1 : -1 / ((n.toNat : ℝ) + 1) ≤ (-1:ℝ) ^ n.toNat / ((n.toNat : ℝ) + 1) :=
    div_le_div_of_nonneg_right hpow.1 (le_of_lt hpos)
  have h2 : (-1:ℝ) ^ n.toNat / ((n.toNat : ℝ) + 1) ≤ 1 / ((n.toNat : ℝ) + 1) :=
    div_le_div_of_nonneg_right hpow.2 (le_of_lt hpos)
  have hsq1 : (0:ℝ) ≤ 1 / ((n.toNat : ℝ) + 1) ^ 2 := by positivity
  have hsq2 : 1 / ((n.toNat : ℝ) + 1) ^ 2 ≤ 1 / ((n.toNat : ℝ) + 1) := by
    gcongr
    have hge1 : (1:ℝ) ≤ (n.toNat : ℝ) + 1 := by linarith [show (0:ℝ) ≤ n.toNat by positivity]
    nlinarith
  have h2d : (2 : ℝ) / ((n.toNat : ℝ) + 1) = 1 / ((n.toNat : ℝ) + 1) + 1 / ((n.toNat : ℝ) + 1) := by ring
  have hn2d : (-2 : ℝ) / ((n.toNat : ℝ) + 1) = -1 / ((n.toNat : ℝ) + 1) + -1 / ((n.toNat : ℝ) + 1) := by ring
  have hneg : (-1 : ℝ) / ((n.toNat : ℝ) + 1) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hpos)
  simp only [←one_div]
  constructor <;> linarith

/-- Example 6.4.15 (d) -/
example : ((fun (n:ℕ) ↦ (2:ℝ)^(-(n:ℤ))):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  have hexp : ((fun (n:ℕ) ↦ ((2:ℝ)⁻¹)^n):Sequence).TendsTo 0 :=
    Sequence.lim_eq.mpr (lim_of_exp (by norm_num) (by norm_num))
  convert hexp using 2
  ext n
  rw [zpow_neg, zpow_natCast, inv_pow]

abbrev Sequence.abs (a:Sequence) : Sequence where
  m := a.m
  seq n := |a n|
  vanish n hn := by simp [a.vanish n hn]


/-- Corollary 6.4.17 (Zero test for sequences) / Exercise 6.4.7 -/
theorem Sequence.tendsTo_zero_iff (a:Sequence) :
  a.TendsTo (0:ℝ) ↔ a.abs.TendsTo (0:ℝ) := by
  -- [Exercise solution]
  simp only [tendsTo_iff, sub_zero, Sequence.abs, abs_abs]

/--
  This helper lemma, implicit in the textbook proofs of Theorem 6.4.18 and Theorem 6.6.8, is made
  explicit here.
-/
theorem Sequence.finite_limsup_liminf_of_bounded {a:Sequence} (hbound: a.IsBounded) :
    (∃ L_plus:ℝ, a.limsup = L_plus) ∧ (∃ L_minus:ℝ, a.liminf = L_minus) := by
  obtain ⟨M, hMpos, hbound⟩ := hbound
  have hlimsup_bound : a.limsup ≤ M := by
    apply a.limsup_le_sup.trans (sup_le_upper _)
    intro n hN; simp
    exact (le_abs_self _).trans (hbound n)
  have hliminf_bound : -M ≤ a.liminf := by
    apply (inf_ge_lower _).trans a.inf_le_liminf
    intro n hN; simp [←coe_neg]; rw [neg_le]
    exact (neg_le_abs _).trans (hbound n)
  constructor
  . use a.limsup.toReal
    symm; apply coe_toReal
    . contrapose! hlimsup_bound; simp [hlimsup_bound]
    replace hliminf_bound := hliminf_bound.trans a.liminf_le_limsup
    contrapose! hliminf_bound; simp [hliminf_bound, ←coe_neg]
  use a.liminf.toReal; symm; apply coe_toReal
  . apply a.liminf_le_limsup.trans at hlimsup_bound
    contrapose! hlimsup_bound; simp [hlimsup_bound]
  contrapose! hliminf_bound; simp [hliminf_bound, ←coe_neg]

/-- Theorem 6.4.18 (Completeness of the reals) -/
theorem Sequence.Cauchy_iff_convergent (a:Sequence) :
  a.IsCauchy ↔ a.Convergent := by
  -- This proof is written to follow the structure of the original text.
  refine ⟨ ?_, IsCauchy.convergent ⟩; intro h
  have ⟨ ⟨ L_plus, hL_plus ⟩, ⟨ L_minus, hL_minus ⟩ ⟩ :=
    finite_limsup_liminf_of_bounded (bounded_of_cauchy h)
  use L_minus; simp [tendsTo_iff_eq_limsup_liminf, hL_minus, hL_plus]
  have hlow : 0 ≤ L_plus - L_minus := by
    have := a.liminf_le_limsup; simp [hL_minus, hL_plus] at this; grind
  have hup (ε:ℝ) (hε: ε>0) : L_plus - L_minus ≤ 2*ε := by
    specialize h ε hε; obtain ⟨N, hN, hsteady⟩ := h
    have hN0 : N ≥ (a.from N).m := by grind
    have hN1 : (a.from N).seq N = a.seq N := by grind
    have h1 : (a N - ε:ℝ) ≤ (a.from N).inf := by
      apply inf_ge_lower; grind [Real.dist_eq, abs_le',EReal.coe_le_coe_iff]
    have h2 : (a.from N).inf ≤ L_minus := by
      simp_rw [←hL_minus, liminf, lowerseq]; apply le_sSup; simp; use N
    have h3 : (a.from N).sup ≤ (a N + ε:ℝ) := by
      apply sup_le_upper; grind [EReal.coe_le_coe_iff, Real.dist_eq, abs_le']
    have h4 : L_plus ≤ (a.from N).sup := by
      simp_rw [←hL_plus, limsup, upperseq]; apply sInf_le; simp; use N
    replace h1 := h1.trans h2
    replace h4 := h4.trans h3
    grind [EReal.coe_le_coe_iff]
  obtain hlow | hlow := le_iff_lt_or_eq.mp hlow
  . specialize hup ((L_plus - L_minus)/3) ?_ <;> linarith
  grind

/-- Exercise 6.4.6 -/
theorem Sequence.sup_not_strict_mono : ∃ (a b:ℕ → ℝ), (∀ n, a n < b n) ∧ ¬ (a:Sequence).sup < (b:Sequence).sup := by
  -- [Exercise solution]
  refine ⟨fun n ↦ 1 - 1 / ((n:ℝ) + 1), fun _ ↦ 1, ?_, ?_⟩
  · intro n
    have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  · rw [not_lt]
    have hb : ((fun (_:ℕ) ↦ (1:ℝ)):Sequence).sup ≤ 1 := by
      apply Sequence.sup_le_upper
      intro n hn
      have hn0 : 0 ≤ n := by simp at hn; exact hn
      simp [hn0]
    have ha : (1:EReal) ≤ ((fun (n:ℕ) ↦ 1 - 1 / ((n:ℝ) + 1)):Sequence).sup := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨r, hr⟩ | htop | hbot := EReal.def ((fun (n:ℕ) ↦ 1 - 1 / ((n:ℝ) + 1)):Sequence).sup
      · rw [←hr] at hlt
        rw [show (1:EReal) = ((1:ℝ):EReal) by rfl, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < 1 - r by linarith)
        have hK_le := Sequence.le_sup (a := ((fun (n:ℕ) ↦ 1 - 1 / ((n:ℝ) + 1)):Sequence)) (n := K) (by simp)
        rw [Sequence.eval_coe, ←hr, EReal.coe_le_coe_iff] at hK_le
        linarith
      · rw [htop] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      · have h0 := Sequence.le_sup (a := ((fun (n:ℕ) ↦ 1 - 1 / ((n:ℝ) + 1)):Sequence)) (n := 0) (by simp)
        rw [hbot] at h0
        exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
    exact hb.trans ha

/-- Exercise 6.4.7 -/
def Sequence.tendsTo_real_iff :
  Decidable (∀ (a:Sequence) (x:ℝ), a.TendsTo x ↔ a.abs.TendsTo x) := by
  -- [Exercise solution]
  -- The first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  set a : Sequence := ((fun (n:ℕ) ↦ (-1:ℝ)^n) : Sequence)
  have habs : a.abs.TendsTo 1 := by
    rw [Sequence.tendsTo_iff]
    intro ε hε
    refine ⟨0, ?_⟩
    intro n hn
    simp [a, hn]
    exact le_of_lt hε
  have ha : a.TendsTo 1 := (h a 1).mpr habs
  rw [Sequence.tendsTo_iff] at ha
  obtain ⟨N, hN⟩ := ha 0.5 (by norm_num)
  set n : ℕ := 2 * N.toNat + 1
  have hnN : (n:ℤ) ≥ N := by omega
  have hclose := hN n hnN
  have hodd : Odd n := ⟨N.toNat, rfl⟩
  simp [a, hodd.neg_one_pow] at hclose
  norm_num at hclose

/-- This definition is needed for Exercises 6.4.8 and 6.4.9. -/
abbrev Sequence.ExtendedLimitPoint (a:Sequence) (x:EReal) : Prop := if x = ⊤ then ¬ a.BddAbove else if x = ⊥ then ¬ a.BddBelow else a.LimitPoint x.toReal

/-- Exercise 6.4.8 (i) -/
theorem Sequence.extended_limit_point_of_limsup (a:Sequence) : a.ExtendedLimitPoint a.limsup := by
  -- [Exercise solution]
  obtain ⟨L, hL⟩ | htop | hbot := EReal.def a.limsup
  · rw [←hL]
    simp only [ExtendedLimitPoint, EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe]
    exact Sequence.limit_point_of_limsup hL.symm
  · rw [htop]
    simp only [ExtendedLimitPoint, ↓reduceIte]
    rintro ⟨M, hM⟩
    have hsup_le : a.sup ≤ M := Sequence.sup_le_upper (fun n hn ↦ EReal.coe_le_coe_iff.mpr (hM n hn))
    have hlim_le : a.limsup ≤ M := a.limsup_le_sup.trans hsup_le
    rw [htop] at hlim_le
    exact EReal.coe_ne_top M (top_le_iff.mp hlim_le)
  · rw [hbot]
    simp only [ExtendedLimitPoint, EReal.infty_neq_neg_infty.symm, ↓reduceIte]
    rintro ⟨M, hM⟩
    have hinf_ge : (M : EReal) ≤ a.inf := Sequence.inf_ge_lower (fun n hn ↦ EReal.coe_le_coe_iff.mpr (hM n hn))
    have hle_lim : (M : EReal) ≤ a.limsup := hinf_ge.trans (a.inf_le_liminf.trans a.liminf_le_limsup)
    rw [hbot] at hle_lim
    exact EReal.coe_ne_bot M (le_bot_iff.mp hle_lim)

/-- Exercise 6.4.8 (ii) -/
theorem Sequence.extended_limit_point_of_liminf (a:Sequence) : a.ExtendedLimitPoint a.liminf := by
  -- [Exercise solution]
  obtain ⟨L, hL⟩ | htop | hbot := EReal.def a.liminf
  · rw [←hL]
    simp only [ExtendedLimitPoint, EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe]
    exact Sequence.limit_point_of_liminf hL.symm
  · rw [htop]
    simp only [ExtendedLimitPoint, ↓reduceIte]
    rintro ⟨M, hM⟩
    have hsup_le : a.sup ≤ M := Sequence.sup_le_upper (fun n hn ↦ EReal.coe_le_coe_iff.mpr (hM n hn))
    have hlim_le : a.liminf ≤ M := a.liminf_le_limsup.trans (a.limsup_le_sup.trans hsup_le)
    rw [htop] at hlim_le
    exact EReal.coe_ne_top M (top_le_iff.mp hlim_le)
  · rw [hbot]
    simp only [ExtendedLimitPoint, EReal.infty_neq_neg_infty.symm, ↓reduceIte]
    rintro ⟨M, hM⟩
    have hinf_ge : (M : EReal) ≤ a.inf := Sequence.inf_ge_lower (fun n hn ↦ EReal.coe_le_coe_iff.mpr (hM n hn))
    have hle_lim : (M : EReal) ≤ a.liminf := hinf_ge.trans a.inf_le_liminf
    rw [hbot] at hle_lim
    exact EReal.coe_ne_bot M (le_bot_iff.mp hle_lim)

theorem Sequence.extended_limit_point_le_limsup {a:Sequence} {L:EReal} (h:a.ExtendedLimitPoint L): L ≤ a.limsup := by
  -- [Exercise solution]
  obtain ⟨r, hr⟩ | rfl | rfl := EReal.def L
  · rw [←hr] at h ⊢
    simp only [ExtendedLimitPoint, EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe] at h
    exact (Sequence.limit_point_between_liminf_limsup h).2
  · simp only [ExtendedLimitPoint, ↓reduceIte] at h
    rw [top_le_iff]
    by_contra hne
    have hex : ∃ x : ℝ, a.limsup < (x : EReal) := by
      obtain ⟨s, hs⟩ | htop | hbot := EReal.def a.limsup
      · rw [←hs]; exact ⟨s + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · exact absurd htop hne
      · rw [hbot]; exact ⟨0, EReal.bot_lt_coe 0⟩
    obtain ⟨x, hx⟩ := hex
    obtain ⟨N, hN, hbound⟩ := a.gt_limsup_bounds hx
    apply h
    set M := max x ((Finset.Icc a.m N).sup' ⟨a.m, Finset.mem_Icc.mpr ⟨le_refl _, hN⟩⟩ a)
    refine ⟨M, ?_⟩
    intro n hn
    by_cases hnN : n < N
    · have hmem : n ∈ Finset.Icc a.m N := Finset.mem_Icc.mpr ⟨hn, le_of_lt hnN⟩
      exact le_trans (Finset.le_sup' a hmem) (le_max_right _ _)
    · push Not at hnN
      have hlt := hbound n hnN
      rw [EReal.coe_lt_coe_iff] at hlt
      exact le_trans (le_of_lt hlt) (le_max_left _ _)
  · exact bot_le

theorem Sequence.extended_limit_point_ge_liminf {a:Sequence} {L:EReal} (h:a.ExtendedLimitPoint L): L ≥ a.liminf := by
  -- [Exercise solution]
  obtain ⟨r, hr⟩ | rfl | rfl := EReal.def L
  · rw [←hr] at h ⊢
    simp only [ExtendedLimitPoint, EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe] at h
    exact (Sequence.limit_point_between_liminf_limsup h).1
  · exact le_top
  · simp only [ExtendedLimitPoint, EReal.infty_neq_neg_infty.symm, ↓reduceIte] at h
    rw [ge_iff_le, le_bot_iff]
    by_contra hne
    have hex : ∃ x : ℝ, (x : EReal) < a.liminf := by
      obtain ⟨s, hs⟩ | htop | hbot := EReal.def a.liminf
      · rw [←hs]; exact ⟨s - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · rw [htop]; exact ⟨0, EReal.coe_lt_top 0⟩
      · exact absurd hbot hne
    obtain ⟨x, hx⟩ := hex
    obtain ⟨N, hN, hbound⟩ := a.lt_liminf_bounds hx
    apply h
    set M := min x ((Finset.Icc a.m N).inf' ⟨a.m, Finset.mem_Icc.mpr ⟨le_refl _, hN⟩⟩ a)
    refine ⟨M, ?_⟩
    intro n hn
    by_cases hnN : n < N
    · have hmem : n ∈ Finset.Icc a.m N := Finset.mem_Icc.mpr ⟨hn, le_of_lt hnN⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le a hmem)
    · push Not at hnN
      have hgt := hbound n hnN
      rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hgt
      exact le_trans (min_le_left _ _) (le_of_lt hgt)

/-- Exercise 6.4.9 -/
theorem Sequence.exists_three_limit_points : ∃ a:Sequence, ∀ L:EReal, a.ExtendedLimitPoint L ↔ L = ⊥ ∨ L = 0 ∨ L = ⊤ := by
  -- [Exercise solution]
  set a : Sequence := ((fun (n:ℕ) ↦ if n % 3 = 0 then (n:ℝ) else if n % 3 = 1 then -(n:ℝ) else 0) : Sequence)
  refine ⟨a, ?_⟩
  intro L
  constructor
  · intro h
    obtain ⟨r, hr⟩ | rfl | rfl := EReal.def L
    · right; left; rw [←hr]
      rw [←hr] at h
      simp only [ExtendedLimitPoint, EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe] at h
      rw [Sequence.limit_point_def] at h
      congr 1
      by_contra hr0
      have hpos : 0 < |r| := abs_pos.mpr hr0
      set ε := |r| / 2
      have hε : 0 < ε := by positivity
      obtain ⟨K, hK⟩ := exists_nat_gt (|r| + ε)
      obtain ⟨n, hn, hclose⟩ := h ε hε (K:ℤ) (by simp [a])
      have hn0 : 0 ≤ n := by omega
      have hKn : K ≤ n.toNat := by omega
      have hmod0 : n.toNat % 3 = 0 ∨ n.toNat % 3 = 1 ∨ n.toNat % 3 = 2 := by omega
      rcases hmod0 with h0 | h1 | h2
      · have han : a n = (n.toNat : ℝ) := by simp [a, hn0, h0]
        rw [han] at hclose
        have hle_abs : (n.toNat : ℝ) - |r| ≤ |n.toNat - r| := by
          have := le_abs_self ((n.toNat : ℝ) - r)
          have := le_abs_self r
          linarith
        have hKn' : (K:ℝ) ≤ n.toNat := by exact_mod_cast hKn
        linarith
      · have han : a n = -(n.toNat : ℝ) := by simp [a, hn0, h1]
        rw [han] at hclose
        have hle_abs : (n.toNat : ℝ) - |r| ≤ |-(n.toNat : ℝ) - r| := by
          have h1' : (n.toNat : ℝ) + r ≤ |-(n.toNat : ℝ) - r| := by
            rw [show -(n.toNat : ℝ) - r = -((n.toNat : ℝ) + r) by ring, abs_neg]
            exact le_abs_self _
          have h2' : -r ≤ |r| := neg_le_abs r
          linarith
        have hKn' : (K:ℝ) ≤ n.toNat := by exact_mod_cast hKn
        linarith
      · have han : a n = 0 := by simp [a, hn0, h2]
        rw [han, zero_sub, abs_neg] at hclose
        dsimp only [ε] at hclose
        linarith
    · right; right; rfl
    · left; rfl
  · rintro (rfl | rfl | rfl)
    · simp only [ExtendedLimitPoint, EReal.infty_neq_neg_infty.symm, ↓reduceIte]
      rintro ⟨M, hM⟩
      obtain ⟨K, hK⟩ := exists_nat_gt (-M)
      set n : ℕ := 3 * K + 1
      have hge := hM n (by simp [a])
      have hn1 : n % 3 = 1 := by omega
      simp [a, hn1] at hge
      have hKn : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
      linarith
    · simp only [ExtendedLimitPoint, EReal.zero_ne_top, ↓reduceIte, EReal.zero_ne_bot, EReal.toReal_zero]
      rw [Sequence.limit_point_def]
      intro ε hε N hN
      have hN0 : 0 ≤ N := by simp at hN; exact hN
      set n : ℕ := 3 * N.toNat + 2
      refine ⟨n, by omega, ?_⟩
      have hn2 : n % 3 = 2 := by omega
      simp [a, hn2]
      exact le_of_lt hε
    · simp only [ExtendedLimitPoint, ↓reduceIte]
      rintro ⟨M, hM⟩
      obtain ⟨K, hK⟩ := exists_nat_gt M
      set n : ℕ := 3 * K
      have hle := hM n (by simp [a])
      have hn0 : n % 3 = 0 := by omega
      simp [a, hn0] at hle
      have hKn : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
      linarith

/-- Exercise 6.4.10 -/
theorem Sequence.limit_points_of_limit_points {a b:Sequence} {c:ℝ} (hab: ∀ n ≥ b.m, a.LimitPoint (b n)) (hbc: b.LimitPoint c) : a.LimitPoint c := by
  -- [Exercise solution]
  simp only [Sequence.limit_point_def] at hab hbc ⊢
  intro ε hε N hN
  obtain ⟨m, hm, hbm⟩ := hbc (ε / 2) (by linarith) b.m (le_refl _)
  obtain ⟨n, hn, han⟩ := hab m hm (ε / 2) (by linarith) N hN
  refine ⟨n, hn, ?_⟩
  have htri : |a n - c| ≤ |a n - b m| + |b m - c| := by
    rw [←Real.dist_eq, ←Real.dist_eq, ←Real.dist_eq]
    exact dist_triangle (a n) (b m) c
  linarith


end Chapter6
