import Mathlib.Tactic
import Analysis.Section_6_4

/-!
# Analysis I, Section 6.5: Some standard limits

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Some standard limits, including limits of sequences of the form 1/n^α, x^n, and x^(1/n).

-/

namespace Chapter6

theorem Sequence.lim_of_const (c:ℝ) :  ((fun (_:ℕ) ↦ c):Sequence).TendsTo c := by
  -- [Exercise solution]
  rw [tendsTo_iff]
  intro ε hε
  use 0
  intro n hn
  have hn0 : 0 ≤ n := by omega
  lift n to ℕ using hn0
  simp [hε.le]

instance Sequence.inst_pow: Pow Sequence ℕ where
  pow a k := {
    m := a.m
    seq n := if n ≥ a.m then a n ^ k else 0
    vanish := by grind
  }

@[simp]
lemma Sequence.pow_eval {a:Sequence} {k: ℕ} {n: ℤ} (hn : n ≥ a.m): (a ^ k) n = a n ^ k := by
  rw [HPow.hPow, instHPow, Pow.pow, inst_pow]
  grind

@[simp]
lemma Sequence.pow_one (a:Sequence) : a^1 = a := by
  ext n; rfl; by_cases h : n ≥ a.m
  · simp [pow_eval h]
  · rw [(a^1).vanish n (by change n < a.m; grind), a.vanish n (by grind)]

lemma Sequence.pow_succ (a:Sequence) (k:ℕ): a^(k+1) = a^k * a := by
  ext x
  . symm; exact Int.min_self a.m
  . simp only [mul_eval]
    by_cases h: x ≥ a.m
    · simp [pow_eval h]
      rfl
    · rw [a.vanish x (by grind), mul_zero]
      exact vanish _ _ (by simp at h; exact h)

/-- Corollary 6.5.1 -/
theorem Sequence.lim_of_power_decay {k:ℕ} :
    ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)^(1/(k+1:ℝ))):Sequence).TendsTo 0 := by
  -- This proof is written to follow the structure of the original text.
  set a := ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)^(1/(k+1:ℝ))):Sequence)
  have ha : a.BddBelow := by use 0; intro n _; simp [a]; positivity
  have ha' : a.IsAntitone := by
    intro n hn; observe hn' : 0 ≤ n+1; simp [a,hn,hn']
    rw [inv_le_inv₀, Real.rpow_le_rpow_iff] <;> try positivity
    simp
  apply convergent_of_antitone ha at ha'
  have hpow (n:ℕ): (a^(n+1)).Convergent ∧ lim (a^(n+1)) = (lim a)^(n+1) := by
    induction n with
    | zero => simp [ha', -dite_pow]
    | succ n ih =>
      rw [pow_succ]; convert lim_mul ih.1 ha' using 1; rw [ih.2]; grind
  have hlim : (lim a)^(k+1) = 0 := by
    rw [←(hpow k).2]; convert lim_harmonic.2; ext; rfl
    simp only [HPow.hPow, Pow.pow, a]; split_ifs with h
    · simp
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      convert Real.rpow_one _; field_simp; push_cast; ring
    · simp
  simp [lim_eq, ha', eq_zero_of_pow_eq_zero hlim]

/-- Lemma 6.5.2 (ratio of absolute value less than one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric {x:ℝ} (hx: |x| < 1) : ((fun (n:ℕ) ↦ x^n):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  by_cases hx0 : x = 0
  · subst hx0
    rw [tendsTo_iff]
    intro ε hε
    use 1
    intro n hn
    have hn0 : 0 ≤ n := by omega
    lift n to ℕ using hn0
    have hnpos : n ≠ 0 := by omega
    simp [zero_pow hnpos, hε.le]
  · have hpos : 0 < |x| := abs_pos.mpr hx0
    have hexp := lim_of_exp hpos hx
    have htends : ((fun (n:ℕ) ↦ |x|^n):Sequence).TendsTo 0 := lim_eq.mpr hexp
    rw [tendsTo_iff] at htends ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htends ε hε
    use max N 0
    intro n hn
    have hnpos : 0 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    lift n to ℕ using hnpos
    have h1 := hN n hnN
    simp only [sub_zero] at h1 ⊢
    simpa [abs_pow] using h1

/-- Lemma 6.5.2 (ratio one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric' {x:ℝ} (hx: x = 1) : ((fun (n:ℕ) ↦ x^n):Sequence).TendsTo 1 := by
  -- [Exercise solution]
  subst hx
  simpa only [one_pow] using lim_of_const 1

/-- Lemma 6.5.2 (ratio minus one or of absolute value greater than one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric'' {x:ℝ} (hx: x = -1 ∨ |x| > 1) :
    ((fun (n:ℕ) ↦ x^n):Sequence).Divergent := by
  -- [Exercise solution]
  rcases hx with rfl | hx
  · intro hconv
    have hcauchy := Sequence.IsCauchy.convergent hconv
    obtain ⟨N, hN, hsteady⟩ := hcauchy 1 (by norm_num)
    have hN0 : 0 ≤ N := by simpa using hN
    lift N to ℕ using hN0
    have hclose := hsteady N (by simp) (N + 1) (by simp)
    rw [Real.Close, Real.dist_eq, Sequence.from_eval _ (by simp), Sequence.from_eval _ (by simp)] at hclose
    have h1 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [eval_coe, h1, eval_coe] at hclose
    have hdiff : (-1 : ℝ) ^ N - (-1 : ℝ) ^ (N + 1) = 2 * (-1 : ℝ) ^ N := by
      rw [_root_.pow_succ]
      ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hclose
    norm_num at hclose
  · intro hconv
    obtain ⟨M, hM0, hM⟩ := Sequence.bounded_of_convergent hconv
    set b : Sequence := ((fun (n:ℕ) ↦ |x|^n):Sequence)
    have hb_mono : b.IsMonotone := by
      intro n hn
      have hn0 : 0 ≤ n := by simpa [b] using hn
      lift n to ℕ using hn0
      have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]
      simp only [b, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, _root_.pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg x) n) hx.le
    have hb_bdd : b.BddAbove := by
      refine ⟨M, fun n hn ↦ ?_⟩
      have hn0 : 0 ≤ n := by simpa [b] using hn
      lift n to ℕ using hn0
      simp only [b, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      have hMn := hM (n : ℤ)
      simp [abs_pow] at hMn
      exact hMn
    have hb_conv : b.Convergent := Sequence.convergent_of_monotone hb_bdd hb_mono
    exact lim_of_exp' hx hb_conv

/-- Lemma 6.5.3 / Exercise 6.5.3 -/
theorem Sequence.lim_of_roots {x:ℝ} (hx: x > 0) :
    ((fun (n:ℕ) ↦ x^(1/(n+1:ℝ))):Sequence).TendsTo 1 := by
  -- [Exercise solution]
  have hgt : ∀ y : ℝ, y > 1 → ((fun (n:ℕ) ↦ y^(1/(n+1:ℝ))):Sequence).TendsTo 1 := by
    intro y hy
    set a : Sequence := ((fun (n:ℕ) ↦ y^(1/(n+1:ℝ))):Sequence)
    have hy0 : 0 < y := by linarith
    have ha_ge : ∀ n : ℕ, 1 ≤ y^(1/(n+1:ℝ)) := by
      intro n
      exact Real.one_le_rpow hy.le (by positivity)
    have ha_bdd : a.BddBelow := by
      refine ⟨1, fun n hn ↦ ?_⟩
      have hn0 : 0 ≤ n := by simpa [a] using hn
      lift n to ℕ using hn0
      simp only [a, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact ha_ge n
    have ha_anti : a.IsAntitone := by
      intro n hn
      have hn0 : 0 ≤ n := by simpa [a] using hn
      lift n to ℕ using hn0
      have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]
      simp only [a, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hy.le
      push_cast
      gcongr
      linarith
    have ha_conv : a.Convergent := Sequence.convergent_of_antitone ha_bdd ha_anti
    set L := lim a
    have ha_tends : a.TendsTo L := Sequence.lim_def ha_conv
    have hL_ge : 1 ≤ L := by
      by_contra hlt
      push Not at hlt
      set ε := (1 - L) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      rw [tendsTo_iff] at ha_tends
      obtain ⟨N, hN⟩ := ha_tends ε hε
      set m : ℕ := (max N 0).toNat
      have hm_ge : (m : ℤ) ≥ N := by omega
      have hclose := hN m hm_ge
      simp only [a, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hclose
      have hle := (abs_le.mp hclose).2
      have hge := ha_ge m
      dsimp [ε] at hle
      linarith
    have hL_le : L ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      have hL_le_term : ∀ n : ℕ, L ≤ y^(1/(n+1:ℝ)) := by
        intro n
        by_contra hlt
        push Not at hlt
        set ε := (L - y^(1/(n+1:ℝ))) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        rw [tendsTo_iff] at ha_tends
        obtain ⟨N, hN⟩ := ha_tends ε hε
        set m : ℕ := max n (max N 0).toNat
        have hmN : (m : ℤ) ≥ N := by omega
        have hmn : n ≤ m := le_max_left _ _
        have hclose := hN m hmN
        simp only [a, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hclose
        have hlow := (abs_le.mp hclose).1
        have hmono : y^(1/(m+1:ℝ)) ≤ y^(1/(n+1:ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hy.le
          gcongr
        dsimp [ε] at hlow
        linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (y / (L - 1))
      have hδ : 0 < L - 1 := by linarith
      have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (L - 1) ≤ L ^ (N + 1) := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ L - 1) (N + 1)
        simpa [add_sub_cancel] using h
      have hpow_le : L ^ (N + 1) ≤ y := by
        calc L ^ (N + 1)
          _ ≤ (y ^ (1 / (N + 1 : ℝ))) ^ (N + 1) := by
            gcongr
            exact hL_le_term N
          _ = (y ^ (1 / (N + 1 : ℝ))) ^ ((N + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = y ^ ((1 / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hy0.le]
          _ = y := by
            have hne : (N : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            rw [one_div_mul_cancel hne, Real.rpow_one]
      have hgt_y : y < ((N + 1 : ℕ) : ℝ) * (L - 1) := by
        have h1 : y < (N : ℝ) * (L - 1) := (div_lt_iff₀ hδ).mp hN
        have h2 : (N : ℝ) * (L - 1) ≤ ((N + 1 : ℕ) : ℝ) * (L - 1) := by
          push_cast
          gcongr
          linarith
        linarith
      linarith
    have hL_eq : L = 1 := le_antisymm hL_le hL_ge
    rwa [hL_eq] at ha_tends
  rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
  · have hy : 1 < x⁻¹ := one_lt_inv₀ hx |>.mpr hx_lt
    have htends := hgt x⁻¹ hy
    rw [tendsTo_iff] at htends ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htends ε hε
    use max N 0
    intro n hn
    have hnpos : 0 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hclose := hN n hnN
    lift n to ℕ using hnpos
    rw [eval_coe] at hclose ⊢
    have hb_ge : 1 ≤ (x⁻¹) ^ (1 / (n + 1 : ℝ)) :=
      Real.one_le_rpow hy.le (by positivity)
    have hinv_eq : x ^ (1 / (n + 1 : ℝ)) = ((x⁻¹) ^ (1 / (n + 1 : ℝ)))⁻¹ := by
      rw [Real.inv_rpow hx.le, inv_inv]
    rw [hinv_eq]
    have hb_pos : 0 < (x⁻¹) ^ (1 / (n + 1 : ℝ)) := by positivity
    have heq : ((x⁻¹) ^ (1 / (n + 1 : ℝ)))⁻¹ - 1 =
        (1 - (x⁻¹) ^ (1 / (n + 1 : ℝ))) / ((x⁻¹) ^ (1 / (n + 1 : ℝ))) := by
      field_simp
    rw [heq, abs_div, abs_sub_comm 1, abs_of_pos hb_pos]
    calc |(x⁻¹) ^ (1 / (n + 1 : ℝ)) - 1| / (x⁻¹) ^ (1 / (n + 1 : ℝ))
      _ ≤ |(x⁻¹) ^ (1 / (n + 1 : ℝ)) - 1| / 1 := by gcongr
      _ = |(x⁻¹) ^ (1 / (n + 1 : ℝ)) - 1| := div_one _
      _ ≤ ε := hclose
  · simpa only [Real.one_rpow] using lim_of_const 1
  · exact hgt x hx_gt

/-- Exercise 6.5.1 (i) -/
theorem Sequence.lim_of_rat_power_decay {q:ℚ} (hq: q > 0) :
    (fun (n:ℕ) ↦ 1/((n+1:ℝ)^(q:ℝ)):Sequence).TendsTo 0 := by
  -- [Exercise solution]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (q : ℝ))
  have hk_le : 1 / ((k : ℝ) + 1) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hqR).mp hk]
  have hdecay := lim_of_power_decay (k := k)
  rw [tendsTo_iff] at hdecay ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hdecay ε hε
  use max N 0
  intro n hn
  have hnpos : 0 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hclose := hN n hnN
  lift n to ℕ using hnpos
  simp only [sub_zero] at hclose ⊢
  have hle : ((n : ℝ) + 1) ^ (1 / ((k : ℝ) + 1)) ≤ ((n : ℝ) + 1) ^ (q : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hk_le
  have hdiv_le : 1 / ((n : ℝ) + 1) ^ (q : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ (1 / ((k : ℝ) + 1)) := by
    gcongr
  rw [abs_of_nonneg (by positivity)] at hclose ⊢
  exact hdiv_le.trans hclose

/-- Exercise 6.5.1 (ii) -/
theorem Sequence.lim_of_rat_power_growth {q:ℚ} (hq: q > 0) :
    (fun (n:ℕ) ↦ ((n+1:ℝ)^(q:ℝ)):Sequence).Divergent := by
  -- [Exercise solution]
  intro hconv
  obtain ⟨M, hM0, hM⟩ := Sequence.bounded_of_convergent hconv
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (q : ℝ))
  have hk_le : 1 / ((k : ℝ) + 1) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hqR).mp hk]
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ (k + 1))
  have hpow_eq : (((N : ℝ) + 1) ^ (1 / ((k : ℝ) + 1))) ^ (k + 1) = (N : ℝ) + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hlt_pow : M ^ (k + 1) < (((N : ℝ) + 1) ^ (1 / ((k : ℝ) + 1))) ^ (k + 1) := by
    rw [hpow_eq]
    linarith
  have hlt : M < ((N : ℝ) + 1) ^ (1 / ((k : ℝ) + 1)) :=
    lt_of_pow_lt_pow_left₀ (k + 1) (by positivity) hlt_pow
  have hle_q : ((N : ℝ) + 1) ^ (1 / ((k : ℝ) + 1)) ≤ ((N : ℝ) + 1) ^ (q : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hk_le
  have hMN := hM (N : ℤ)
  rw [eval_coe, abs_of_pos (by positivity)] at hMN
  linarith

end Chapter6
