import Mathlib.Tactic
import Analysis.Section_5_5


/-!
# Analysis I, Section 5.6: Real exponentiation, part I

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Exponentiating reals to natural numbers and integers.
- nth roots.
- Raising a real to a rational number.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/-- Definition 5.6.1 (Exponentiating a real by a natural number). Here we use the
    Mathlib definition coming from {name}`Monoid`. -/

lemma Real.pow_zero (x: Real) : x ^ 0 = 1 := rfl

lemma Real.pow_succ (x: Real) (n:ℕ) : x ^ (n+1) = (x ^ n) * x := rfl

lemma Real.pow_of_coe (q: ℚ) (n:ℕ) : (q:Real) ^ n = (q ^ n:ℚ) := by
  induction n with
  | zero => simp
  | succ n _ => simp

/- The claims below can be handled easily by existing Mathlib API (as `Real` already is known
to be a `Field`), but the spirit of the exercises is to adapt the proofs of
Proposition 4.3.10 that you previously established. -/

/-- Analogue of Proposition 4.3.10(a) (sum of exponents) -/
theorem Real.pow_add (x:Real) (m n:ℕ) : x^n * x^m = x^(n+m) := by
  -- [Exercise solution]
  induction m with
  | zero => rw [pow_zero, mul_one, add_zero]
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← pow_succ, add_assoc]

/-- Analogue of Proposition 4.3.10(a) (product of exponents) -/
theorem Real.pow_mul (x:Real) (m n:ℕ) : (x^n)^m = x^(n*m) := by
  -- [Exercise solution]
  induction m with
  | zero => rw [pow_zero, mul_zero, pow_zero]
  | succ m ih => rw [pow_succ, ih, pow_add, mul_add, mul_one]

/-- Analogue of Proposition 4.3.10(a) (power of a product) -/
theorem Real.mul_pow (x y:Real) (n:ℕ) : (x*y)^n = x^n * y^n := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    ring

/-- Analogue of Proposition 4.3.10(b) -/
theorem Real.pow_eq_zero (x:Real) (n:ℕ) (hn : 0 < n) : x^n = 0 ↔ x = 0 := by
  -- [Exercise solution]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [pow_succ, pow_zero, one_mul]
    · rw [pow_succ, mul_eq_zero, ih hn', or_self]

/-- Analogue of Proposition 4.3.10(c) (nonnegativity) -/
theorem Real.pow_nonneg {x:Real} (n:ℕ) (hx: x ≥ 0) : x^n ≥ 0 := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero]; norm_num
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih hx

/-- Analogue of Proposition 4.3.10(c) (positivity) -/
theorem Real.pow_pos {x:Real} (n:ℕ) (hx: x > 0) : x^n > 0 := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero]; norm_num
  | succ n ih => rw [pow_succ]; exact mul_pos ih hx

/-- Analogue of Proposition 4.3.10(c) (monotone, non-strict) -/
theorem Real.pow_ge_pow (x y:Real) (n:ℕ) (hxy: x ≥ y) (hy: y ≥ 0) : x^n ≥ y^n := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hxy hy (pow_nonneg n (by linarith))

/-- Analogue of Proposition 4.3.10(c) (monotone, strict) -/
theorem Real.pow_gt_pow (x y:Real) (n:ℕ) (hxy: x > y) (hy: y ≥ 0) (hn: n > 0) : x^n > y^n := by
  -- [Exercise solution]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [pow_succ, pow_succ, pow_zero, pow_zero, one_mul, one_mul]
      exact hxy
    · rw [pow_succ, pow_succ]
      have hx_pos : x > 0 := by linarith
      have hy_nonneg : y^n ≥ 0 := pow_nonneg n hy
      calc
        x^n * x > y^n * x := mul_lt_mul_of_pos_right (ih hn') hx_pos
        _ ≥ y^n * y := mul_le_mul_of_nonneg_left (le_of_lt hxy) hy_nonneg

/-- Analogue of Proposition 4.3.10(d) -/
theorem Real.pow_abs (x:Real) (n:ℕ) : |x|^n = |x^n| := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero, pow_zero, abs_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, abs_mul]

/-- Definition 5.6.2 (Exponentiating a real by an integer). Here we use the Mathlib definition coming from {name}`DivInvMonoid`. -/
lemma Real.pow_eq_pow (x: Real) (n:ℕ): x ^ (n:ℤ) = x ^ n := by rfl

@[simp]
lemma Real.zpow_zero (x: Real) : x ^ (0:ℤ) = 1 := by rfl

lemma Real.zpow_neg {x:Real} (n:ℕ) : x^(-n:ℤ) = 1 / (x^n) := by simp

/-- Analogue of Proposition 4.3.12(a) (sum of exponents) -/
theorem Real.zpow_add (x:Real) (n m:ℤ) (hx: x ≠ 0): x^n * x^m = x^(n+m) := by
  -- [Exercise solution]
  have hpow_ne : ∀ k : ℕ, x ^ k ≠ 0 := fun k => by
    cases k with
    | zero => rw [pow_zero]; norm_num
    | succ k => rw [ne_eq, pow_eq_zero _ _ (Nat.succ_pos k)]; exact hx
  have aux : ∀ (a b : ℕ), x ^ (a : ℤ) * x ^ (-(b : ℤ)) = x ^ ((a : ℤ) - (b : ℤ)) := by
    intro a b
    rw [pow_eq_pow, zpow_neg]
    rcases le_or_gt b a with hba | hab
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hba
      have h1 : ((c + b : ℕ) : ℤ) - (b : ℤ) = (c : ℤ) := by omega
      rw [h1, pow_eq_pow, ← pow_add]
      have hb : x ^ b ≠ 0 := hpow_ne b
      field_simp [hb]
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
      have h1 : (a : ℤ) - ((a + c : ℕ) : ℤ) = -(c : ℤ) := by omega
      rw [h1, zpow_neg, ← pow_add]
      have ha : x ^ a ≠ 0 := hpow_ne a
      have hc : x ^ c ≠ 0 := hpow_ne c
      field_simp [ha, hc]
  rcases le_or_gt 0 n with hn | hn <;> rcases le_or_gt 0 m with hm | hm
  · lift n to ℕ using hn
    lift m to ℕ using hm
    rw [pow_eq_pow, pow_eq_pow, ← Nat.cast_add, pow_eq_pow, pow_add]
  · lift n to ℕ using hn
    have hm' : 0 ≤ -m := by omega
    lift -m to ℕ using hm' with b hb
    have hm_eq : m = -(b : ℤ) := by omega
    rw [hm_eq, show (n : ℤ) + -(b : ℤ) = (n : ℤ) - (b : ℤ) from rfl]
    exact aux n b
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    lift m to ℕ using hm
    rw [hn_eq, mul_comm, add_comm, show (m : ℤ) + -(a : ℤ) = (m : ℤ) - (a : ℤ) from rfl]
    exact aux m a
  · have hn' : 0 ≤ -n := by omega
    have hm' : 0 ≤ -m := by omega
    lift -n to ℕ using hn' with a ha
    lift -m to ℕ using hm' with b hb
    have hn_eq : n = -(a : ℤ) := by omega
    have hm_eq : m = -(b : ℤ) := by omega
    have hnm : n + m = -((a + b : ℕ) : ℤ) := by omega
    rw [hnm, hn_eq, hm_eq, zpow_neg, zpow_neg, zpow_neg, ← pow_add]
    have ha' : x ^ a ≠ 0 := hpow_ne a
    have hb' : x ^ b ≠ 0 := hpow_ne b
    field_simp [ha', hb']

/-- Analogue of Proposition 4.3.12(a) (product of exponents) -/
theorem Real.zpow_mul (x:Real) (n m:ℤ) : (x^n)^m = x^(n*m) := by
  -- [Exercise solution]
  have one_pow_nat : ∀ k : ℕ, (1 : Real) ^ k = 1 := fun k => by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ, ih, mul_one]
  have one_div_pow_nat : ∀ (z : Real) (b : ℕ), (1 / z) ^ b = 1 / (z ^ b) := fun z b => by
    induction b with
    | zero => rw [pow_zero, pow_zero, div_one]
    | succ b ih =>
      rw [pow_succ, pow_succ, ih]
      ring
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : ∀ k : ℤ, (0 : Real) ^ k = if k = 0 then 1 else 0 := by
      intro k
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · have hk' : 0 ≤ -k := by omega
        lift -k to ℕ using hk' with a ha
        have hk_eq : k = -(a : ℤ) := by omega
        have ha_pos : 0 < a := by omega
        rw [hk_eq, zpow_neg, (pow_eq_zero 0 a ha_pos).mpr rfl, div_zero]
        simp [show -(a : ℤ) ≠ 0 by omega]
      · simp
      · lift k to ℕ using hk.le with a
        have ha_pos : 0 < a := by omega
        rw [pow_eq_pow, (pow_eq_zero 0 a ha_pos).mpr rfl]
        simp [show a ≠ 0 by omega]
    rw [hzero n]
    split_ifs with hn
    · subst hn
      rw [zero_mul, hzero 0]
      simp only [↓reduceIte]
      rcases le_or_gt 0 m with hm | hm
      · lift m to ℕ using hm
        rw [pow_eq_pow, one_pow_nat]
      · have hm' : 0 ≤ -m := by omega
        lift -m to ℕ using hm' with b hb
        have hm_eq : m = -(b : ℤ) := by omega
        rw [hm_eq, zpow_neg, one_pow_nat, div_one]
    · rw [hzero m, hzero (n * m)]
      have hmul : n * m = 0 ↔ m = 0 := mul_eq_zero_iff_left hn
      simp [hmul]
  · rcases le_or_gt 0 n with hn | hn <;> rcases le_or_gt 0 m with hm | hm
    · lift n to ℕ using hn
      lift m to ℕ using hm
      rw [pow_eq_pow, pow_eq_pow, ← Nat.cast_mul, pow_eq_pow, pow_mul]
    · lift n to ℕ using hn
      have hm' : 0 ≤ -m := by omega
      lift -m to ℕ using hm' with b hb
      have hm_eq : m = -(b : ℤ) := by omega
      have hnm : (n : ℤ) * m = -((n * b : ℕ) : ℤ) := by rw [hm_eq]; push_cast; ring
      rw [hnm, pow_eq_pow, hm_eq, zpow_neg, zpow_neg, pow_mul]
    · have hn' : 0 ≤ -n := by omega
      lift -n to ℕ using hn' with a ha
      have hn_eq : n = -(a : ℤ) := by omega
      lift m to ℕ using hm
      have hnm : n * (m : ℤ) = -((a * m : ℕ) : ℤ) := by rw [hn_eq]; push_cast; ring
      rw [hnm, hn_eq, zpow_neg, pow_eq_pow, one_div_pow_nat, pow_mul, zpow_neg]
    · have hn' : 0 ≤ -n := by omega
      have hm' : 0 ≤ -m := by omega
      lift -n to ℕ using hn' with a ha
      lift -m to ℕ using hm' with b hb
      have hn_eq : n = -(a : ℤ) := by omega
      have hm_eq : m = -(b : ℤ) := by omega
      have hnm : n * m = ((a * b : ℕ) : ℤ) := by rw [hn_eq, hm_eq]; push_cast; ring
      rw [hnm, hn_eq, hm_eq, zpow_neg, zpow_neg, one_div_pow_nat, pow_mul, pow_eq_pow, one_div_one_div]

/-- Analogue of Proposition 4.3.12(a) (power of a product) -/
theorem Real.mul_zpow (x y:Real) (n:ℤ) : (x*y)^n = x^n * y^n := by
  -- [Exercise solution]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_pow, pow_eq_pow, pow_eq_pow, mul_pow]
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_neg, zpow_neg, mul_pow]
    ring

/-- Analogue of Proposition 4.3.12(b) (positivity) -/
theorem Real.zpow_pos {x:Real} (n:ℤ) (hx: x > 0) : x^n > 0 := by
  -- [Exercise solution]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_pow]
    exact pow_pos n hx
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg]
    exact one_div_pos.mpr (pow_pos a hx)

/-- Analogue of Proposition 4.3.12(b) (monotone) -/
theorem Real.zpow_ge_zpow {x y:Real} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n > 0): x^n ≥ y^n := by
  -- [Exercise solution]
  lift n to ℕ using hn.le
  rw [pow_eq_pow, pow_eq_pow]
  exact pow_ge_pow x y n hxy (le_of_lt hy)

theorem Real.zpow_ge_zpow_ofneg {x y:Real} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n < 0) : x^n ≤ y^n := by
  -- [Exercise solution]
  have hn' : 0 ≤ -n := by omega
  lift -n to ℕ using hn' with a ha
  have hn_eq : n = -(a : ℤ) := by omega
  rw [hn_eq, zpow_neg, zpow_neg]
  exact one_div_le_one_div_of_le (pow_pos a hy) (pow_ge_pow x y a hxy (le_of_lt hy))

/-- Analogue of Proposition 4.3.12(c) -/
theorem Real.zpow_inj {x y:Real} {n:ℤ} (hx: x > 0) (hy : y > 0) (hn: n ≠ 0) (hxy: x^n = y^n) : x = y := by
  -- [Exercise solution]
  have ne_of_lt : ∀ {a b : Real}, 0 < a → a < b → a ^ n ≠ b ^ n := by
    intro a b ha hab heq
    rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
    · have hn' : 0 ≤ -n := by omega
      lift -n to ℕ using hn' with k hk
      have hn_eq : n = -(k : ℤ) := by omega
      have hk_pos : 0 < k := by omega
      have hpow : a ^ k < b ^ k := pow_gt_pow b a k hab (le_of_lt ha) hk_pos
      have hinv : 1 / b ^ k < 1 / a ^ k := one_div_lt_one_div_of_lt (pow_pos k ha) hpow
      rw [hn_eq, zpow_neg, zpow_neg] at heq
      linarith
    · lift n to ℕ using hn_pos.le with k
      have hk_pos : 0 < k := by omega
      have hpow : a ^ k < b ^ k := pow_gt_pow b a k hab (le_of_lt ha) hk_pos
      rw [pow_eq_pow, pow_eq_pow] at heq
      linarith
  rcases lt_trichotomy x y with h | rfl | h
  · exact absurd hxy (ne_of_lt hx h)
  · rfl
  · exact absurd hxy.symm (ne_of_lt hy h)

/-- Analogue of Proposition 4.3.12(d) -/
theorem Real.zpow_abs (x:Real) (n:ℤ) : |x|^n = |x^n| := by
  -- [Exercise solution]
  have abs_one_div : ∀ z : Real, 1 / |z| = |1 / z| := by
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hinv : 1 / z < 0 := one_div_neg.mpr hz
      rw [_root_.abs_of_neg hz, _root_.abs_of_neg hinv]
      ring
    · rw [abs_zero, div_zero, abs_zero]
    · have hinv : 0 < 1 / z := one_div_pos.mpr hz
      rw [_root_.abs_of_pos hz, _root_.abs_of_pos hinv]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_pow, pow_eq_pow, pow_abs]
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_neg, pow_abs, abs_one_div]

/-- Definition 5.6.2. We permit "junk values" when {lean}`x` is negative or {lean}`n` vanishes. -/
noncomputable abbrev Real.root (x:Real) (n:ℕ) : Real := sSup { y:Real | y ≥ 0 ∧ y^n ≤ x }

noncomputable abbrev Real.sqrt (x:Real) := x.root 2

/-- Lemma 5.6.5 (Existence of n^th roots) -/
theorem Real.rootset_nonempty {x:Real} (hx: x ≥ 0) (n:ℕ) (hn: n ≥ 1) : { y:Real | y ≥ 0 ∧ y^n ≤ x }.Nonempty := by
  use 0
  -- [Exercise solution]
  refine ⟨le_refl 0, ?_⟩
  rw [(pow_eq_zero 0 n (by omega)).mpr rfl]
  exact hx

theorem Real.rootset_bddAbove {x:Real} (n:ℕ) (hn: n ≥ 1) : BddAbove { y:Real | y ≥ 0 ∧ y^n ≤ x } := by
  -- This proof is written to follow the structure of the original text.
  rw [_root_.bddAbove_def]
  obtain h | h := le_or_gt x 1
  . use 1; intro y hy; simp at hy
    by_contra! hy'
    replace hy' : 1 < y^n := by
      -- [Exercise solution]
      have hpow := pow_gt_pow y 1 n hy' (by norm_num) (by omega)
      simpa using hpow
    linarith
  use x; intro y hy; simp at hy
  by_contra! hy'
  replace hy' : x < y^n := by
    -- [Exercise solution]
    have hpow := pow_gt_pow y x n hy' (by linarith) (by omega)
    have hx_le : x ≤ x^n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
      rw [hk, ← pow_add]
      have h1 : 1 ≤ x^k := by
        simpa using pow_ge_pow x 1 k (le_of_lt h) (by norm_num)
      calc
        x = 1 * x := by ring
        _ ≤ x^k * x := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = x^k * x^1 := by rw [pow_succ, pow_zero, one_mul]
    linarith
  linarith

/-- Lemma 5.6.6 (ab) / Exercise 5.6.1 -/
theorem Real.eq_root_iff_pow_eq {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  y = x.root n ↔ y^n = x := by
  -- [Exercise solution]
  set E := { z : Real | z ≥ 0 ∧ z^n ≤ x }
  have hE_ne : E.Nonempty := rootset_nonempty hx n hn
  have hE_bdd : BddAbove E := rootset_bddAbove n hn
  have hr_nonneg : x.root n ≥ 0 := by
    apply le_csSup hE_bdd
    refine ⟨le_refl 0, ?_⟩
    rw [(pow_eq_zero 0 n (by omega)).mpr rfl]
    exact hx
  have hbound : ∀ (m : ℕ), m ≥ 1 → ∀ (M : Real), M ≥ 0 → ∃ C > 0, ∀ (a : Real), 0 ≤ a → a ≤ M → ∀ (ε : Real), 0 ≤ ε → ε ≤ 1 → (a + ε)^m ≤ a^m + C * ε := by
    intro m hm M hM
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨1, by norm_num, ?_⟩
        intro a _ _ ε _ _
        simp
      · obtain ⟨C, hC_pos, hC⟩ := ih hk
        refine ⟨M^k + C * M + C, by positivity, ?_⟩
        intro a ha haM ε hε0 hε1
        have hak : (a + ε)^k ≤ a^k + C * ε := hC a ha haM ε hε0 hε1
        have h1 : a^k ≤ M^k := pow_ge_pow M a k haM ha
        have h2 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε0
        calc
          (a + ε)^(k + 1) = (a + ε)^k * (a + ε) := pow_succ (a + ε) k
          _ ≤ (a^k + C * ε) * (a + ε) := by
            apply mul_le_mul_of_nonneg_right hak
            linarith
          _ = a^k * a + a^k * ε + C * a * ε + C * (ε * ε) := by ring
          _ ≤ a^(k + 1) + M^k * ε + C * M * ε + C * (1 * ε) := by
            rw [pow_succ]
            have h3 : a^k * ε ≤ M^k * ε := mul_le_mul_of_nonneg_right h1 hε0
            have h4 : C * a * ε ≤ C * M * ε := by
              apply mul_le_mul_of_nonneg_right _ hε0
              exact mul_le_mul_of_nonneg_left haM (le_of_lt hC_pos)
            have h5 : C * (ε * ε) ≤ C * (1 * ε) := mul_le_mul_of_nonneg_left h2 (le_of_lt hC_pos)
            linarith
          _ = a^(k + 1) + (M^k + C * M + C) * ε := by ring
  have hr_pow : (x.root n)^n = x := by
    set r := x.root n
    obtain hgt | hlt | heq := trichotomous' (r^n) x
    · exfalso
      have hr_pos : r > 0 := by
        rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
        · have : r^n = 0 := by rw [← hr0]; exact (pow_eq_zero 0 n (by omega)).mpr rfl
          linarith
        · exact hrpos
      obtain ⟨C, hC_pos, hC⟩ := hbound n hn r hr_nonneg
      set ε := min (min r 1) ((r^n - x) / (2 * C))
      have hε_pos : 0 < ε := by
        apply lt_min
        · exact lt_min hr_pos (by norm_num)
        · apply div_pos <;> linarith
      have hε_ler : ε ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
      have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hε_bound : C * ε < r^n - x := by
        have hle : ε ≤ (r^n - x) / (2 * C) := min_le_right _ _
        have hmul : C * ε ≤ C * ((r^n - x) / (2 * C)) := mul_le_mul_of_nonneg_left hle (le_of_lt hC_pos)
        have hcalc : C * ((r^n - x) / (2 * C)) = (r^n - x) / 2 := by field_simp
        linarith
      have hstep := hC (r - ε) (by linarith) (by linarith) ε (le_of_lt hε_pos) hε_le1
      have hsub_add : (r - ε) + ε = r := by ring
      rw [hsub_add] at hstep
      have hx_lt : x < (r - ε)^n := by linarith
      have hub : r - ε ∈ upperBounds E := by
        intro z hz
        by_contra! hz_gt
        have hz_pow : (r - ε)^n ≤ z^n := pow_ge_pow z (r - ε) n (le_of_lt hz_gt) (by linarith)
        linarith [hz.2]
      have hle : r ≤ r - ε := csSup_le hE_ne hub
      linarith
    · obtain ⟨C, hC_pos, hC⟩ := hbound n hn r hr_nonneg
      set ε := min 1 ((x - r^n) / (2 * C))
      have hε_pos : 0 < ε := by
        apply lt_min (by norm_num)
        apply div_pos <;> linarith
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_bound : C * ε < x - r^n := by
        have hle : ε ≤ (x - r^n) / (2 * C) := min_le_right _ _
        have hmul : C * ε ≤ C * ((x - r^n) / (2 * C)) := mul_le_mul_of_nonneg_left hle (le_of_lt hC_pos)
        have hcalc : C * ((x - r^n) / (2 * C)) = (x - r^n) / 2 := by field_simp
        linarith
      have hpow_lt : (r + ε)^n ≤ x := by
        have hstep := hC r hr_nonneg (le_refl r) ε (le_of_lt hε_pos) hε_le1
        linarith
      have hmem : r + ε ∈ E := ⟨by linarith, hpow_lt⟩
      have hle : r + ε ≤ r := le_csSup hE_bdd hmem
      linarith
    · exact heq
  constructor
  · intro heq
    rw [heq]
    exact hr_pow
  · intro heq
    obtain hgt | hlt | heq' := trichotomous' y (x.root n)
    · have := pow_gt_pow y (x.root n) n hgt hr_nonneg (by omega)
      linarith
    · have := pow_gt_pow (x.root n) y n hlt hy (by omega)
      linarith
    · exact heq'

/-- Lemma 5.6.6 (c) (nonnegativity) / Exercise 5.6.1 -/
theorem Real.root_nonneg {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) : x.root n ≥ 0 := by
  -- [Exercise solution]
  apply le_csSup (rootset_bddAbove n hn)
  refine ⟨le_refl 0, ?_⟩
  rw [(pow_eq_zero 0 n (by omega)).mpr rfl]
  exact hx

/-- Lemma 5.6.6 (c) (positivity) / Exercise 5.6.1 -/
theorem Real.root_pos {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) : x.root n > 0 ↔ x > 0 := by
  -- [Exercise solution]
  have hpow : (x.root n)^n = x := (eq_root_iff_pow_eq hx (root_nonneg hx hn) hn).mp rfl
  constructor
  · intro hr
    rw [← hpow]
    exact pow_pos n hr
  · intro hx_pos
    rcases eq_or_lt_of_le (root_nonneg hx hn) with hr0 | hrpos
    · have : (x.root n)^n = 0 := by rw [← hr0]; exact (pow_eq_zero 0 n (by omega)).mpr rfl
      linarith
    · exact hrpos

theorem Real.pow_of_root {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  (x.root n)^n = x := by
  -- [Exercise solution]
  exact (eq_root_iff_pow_eq hx (root_nonneg hx hn) hn).mp rfl

theorem Real.root_of_pow {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  (x^n).root n = x := by
  -- [Exercise solution]
  exact ((eq_root_iff_pow_eq (pow_nonneg n hx) hx hn).mpr rfl).symm

/-- Lemma 5.6.6 (d) / Exercise 5.6.1 -/
theorem Real.root_mono {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) : x > y ↔ x.root n > y.root n := by
  -- [Exercise solution]
  have hrx : (x.root n)^n = x := pow_of_root hx hn
  have hry : (y.root n)^n = y := pow_of_root hy hn
  have hrx0 : x.root n ≥ 0 := root_nonneg hx hn
  have hry0 : y.root n ≥ 0 := root_nonneg hy hn
  constructor
  · intro hxy
    by_contra! hle
    have := pow_ge_pow (y.root n) (x.root n) n hle hrx0
    linarith
  · intro hr
    have := pow_gt_pow (x.root n) (y.root n) n hr hry0 (by omega)
    linarith

/-- Lemma 5.6.6 (e) (base greater than one) / Exercise 5.6.1 -/
theorem Real.root_mono_of_gt_one {x : Real} (hx: x > 1) {k l: ℕ} (hkl: k > l) (hl: l ≥ 1) : x.root k < x.root l := by
  -- [Exercise solution]
  have hx0 : x ≥ 0 := by linarith
  have hk : k ≥ 1 := by omega
  set a := x.root k
  set b := x.root l
  have ha_pow : a^k = x := pow_of_root hx0 hk
  have hb_pow : b^l = x := pow_of_root hx0 hl
  have ha0 : a ≥ 0 := root_nonneg hx0 hk
  have hb0 : b ≥ 0 := root_nonneg hx0 hl
  have hb_gt_one : b > 1 := by
    by_contra! hle
    have : b^l ≤ 1^l := pow_ge_pow 1 b l hle hb0
    simp at this
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hkl)
  have hm_pos : m > 0 := by omega
  have hbm_gt_one : b^m > 1 := by
    have := pow_gt_pow b 1 m hb_gt_one (by norm_num) hm_pos
    simpa using this
  have hbk_gt_bl : b^k > b^l := by
    rw [hm, ← pow_add]
    calc
      b^l = b^l * 1 := by ring
      _ < b^l * b^m := mul_lt_mul_of_pos_left hbm_gt_one (pow_pos l (by linarith))
  by_contra! hle
  have hak_ge_bk : a^k ≥ b^k := pow_ge_pow a b k hle hb0
  linarith

/-- Lemma 5.6.6 (e) (base less than one) / Exercise 5.6.1 -/
theorem Real.root_mono_of_lt_one {x : Real} (hx0: 0 < x) (hx: x < 1) {k l: ℕ} (hkl: k > l) (hl: l ≥ 1) : x.root k > x.root l := by
  -- [Exercise solution]
  have hx_nonneg : x ≥ 0 := le_of_lt hx0
  have hk : k ≥ 1 := by omega
  set a := x.root k
  set b := x.root l
  have ha_pow : a^k = x := pow_of_root hx_nonneg hk
  have hb_pow : b^l = x := pow_of_root hx_nonneg hl
  have ha0 : a ≥ 0 := root_nonneg hx_nonneg hk
  have hb0 : b ≥ 0 := root_nonneg hx_nonneg hl
  have hb_pos : b > 0 := (root_pos hx_nonneg hl).mpr hx0
  have hb_lt_one : b < 1 := by
    by_contra! hge
    have : 1^l ≤ b^l := pow_ge_pow b 1 l hge (by norm_num)
    simp at this
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hkl)
  have hm_pos : m > 0 := by omega
  have hbm_lt_one : b^m < 1 := by
    have := pow_gt_pow 1 b m hb_lt_one hb0 hm_pos
    simpa using this
  have hbk_lt_bl : b^k < b^l := by
    rw [hm, ← pow_add]
    calc
      b^l * b^m < b^l * 1 := mul_lt_mul_of_pos_left hbm_lt_one (pow_pos l hb_pos)
      _ = b^l := by ring
  by_contra! hle
  have hak_le_bk : a^k ≤ b^k := pow_ge_pow b a k hle ha0
  linarith

/-- Lemma 5.6.6 (e) (base one) / Exercise 5.6.1 -/
theorem Real.root_of_one {k: ℕ} (hk: k ≥ 1): (1:Real).root k = 1 := by
  -- [Exercise solution]
  exact ((eq_root_iff_pow_eq (by norm_num) (by norm_num) hk).mpr (by simp)).symm

/-- Lemma 5.6.6 (f) / Exercise 5.6.1 -/
theorem Real.root_mul {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) : (x*y).root n = (x.root n) * (y.root n) := by
  -- [Exercise solution]
  apply Eq.symm
  rw [eq_root_iff_pow_eq (mul_nonneg hx hy) (mul_nonneg (root_nonneg hx hn) (root_nonneg hy hn)) hn]
  rw [mul_pow, pow_of_root hx hn, pow_of_root hy hn]

/-- Lemma 5.6.6 (g) / Exercise 5.6.1 -/
theorem Real.root_root {x:Real} (hx: x ≥ 0) {n m:ℕ} (hn: n ≥ 1) (hm: m ≥ 1): (x.root n).root m = x.root (n*m) := by
  -- [Exercise solution]
  have hnm : n * m ≥ 1 := by nlinarith
  rw [eq_root_iff_pow_eq hx (root_nonneg (root_nonneg hx hn) hm) hnm]
  rw [mul_comm n m, ← pow_mul, pow_of_root (root_nonneg hx hn) hm, pow_of_root hx hn]

theorem Real.root_one {x:Real} (hx: x > 0): x.root 1 = x := by
  -- [Exercise solution]
  apply Eq.symm
  rw [eq_root_iff_pow_eq (le_of_lt hx) (le_of_lt hx) (le_refl 1)]
  simp

theorem Real.pow_cancel {y z:Real} (hy: y > 0) (hz: z > 0) {n:ℕ} (hn: n ≥ 1)
  (h: y^n = z^n) : y = z := by
  -- [Exercise solution]
  have hy_eq : y = (z^n).root n := (eq_root_iff_pow_eq (pow_nonneg n (le_of_lt hz)) (le_of_lt hy) hn).mpr h
  rw [hy_eq, root_of_pow (le_of_lt hz) hn]

example : ¬(∀ (y:Real) (z:Real) (n:ℕ) (_: n ≥ 1) (_: y^n = z^n), y = z) := by
  simp; refine ⟨ (-3), 3, 2, ?_, ?_, ?_ ⟩ <;> norm_num

/-- Definition 5.6.7 -/
noncomputable abbrev Real.ratPow (x:Real) (q:ℚ) : Real := (x.root q.den)^(q.num)

noncomputable instance Real.instRatPow : Pow Real ℚ where
  pow x q := x.ratPow q

theorem Rat.eq_quot (q:ℚ) : ∃ a:ℤ, ∃ b:ℕ, b > 0 ∧ q = a / b := by
  use q.num, q.den; have := q.den_nz
  refine ⟨ by omega, (Rat.num_div_den q).symm ⟩

/-- Lemma 5.6.8 -/
theorem Real.pow_root_eq_pow_root {a a':ℤ} {b b':ℕ} (hb: b > 0) (hb' : b' > 0)
  (hq : (a/b:ℚ) = (a'/b':ℚ)) {x:Real} (hx: x > 0) :
    (x.root b')^(a') = (x.root b)^(a) := by
  -- This proof is written to follow the structure of the original text.
  wlog ha: a > 0 generalizing a b a' b'
  . simp at ha
    obtain ha | ha := le_iff_lt_or_eq.mp ha
    . replace hq : ((-a:ℤ)/b:ℚ) = ((-a':ℤ)/b':ℚ) := by
        push_cast at *; ring_nf at *; simp [hq]
      specialize this hb hb' hq (by linarith)
      simpa [zpow_neg] using this
    have : a' = 0 := by
      -- [Exercise solution]
      have hq' := hq
      rw [ha] at hq'
      field_simp at hq'
      norm_cast at hq'
      simp at hq'
      omega
    simp_all
  have : a' > 0 := by
    -- [Exercise solution]
    have hq' := hq
    field_simp at hq'
    norm_cast at hq'
    nlinarith
  field_simp at hq
  lift a to ℕ using by order
  lift a' to ℕ using by order
  norm_cast at *
  set y := x.root (a*b')
  have h1 : y = (x.root b').root a := by rw [root_root, mul_comm] <;> linarith
  have h2 : y = (x.root b).root a' := by rw [root_root, ←hq] <;> linarith
  have h3 : y^a = x.root b' := by rw [h1]; apply pow_of_root (root_nonneg _ _) <;> linarith
  have h4 : y^a' = x.root b := by rw [h2]; apply pow_of_root (root_nonneg _ _) <;> linarith
  rw [←h3, pow_mul, mul_comm, ←pow_mul, h4]

theorem Real.ratPow_def {x:Real} (hx: x > 0) (a:ℤ) {b:ℕ} (hb: b > 0) : x^(a/b:ℚ) = (x.root b)^a := by
  set q := (a/b:ℚ)
  convert pow_root_eq_pow_root hb _ _ hx
  . have := q.den_nz; omega
  rw [Rat.num_div_den q]

theorem Real.ratPow_eq_root {x:Real} (hx: x > 0) {n:ℕ} (hn: n ≥ 1) : x^(1/n:ℚ) = x.root n := by
  -- [Exercise solution]
  have hn_pos : n > 0 := by omega
  have h1 : (1 / n : ℚ) = ((1 : ℤ) / n : ℚ) := by norm_num
  rw [h1, ratPow_def hx 1 hn_pos]
  simp

theorem Real.ratPow_eq_pow {x:Real} (hx: x > 0) (n:ℤ) : x^(n:ℚ) = x^n := by
  -- [Exercise solution]
  have h1 : (n : ℚ) = (n / (1 : ℕ) : ℚ) := by simp
  rw [h1, ratPow_def hx n (by norm_num : (1 : ℕ) > 0), root_one hx]

/-- Lemma 5.6.9(a) / Exercise 5.6.2 -/
theorem Real.ratPow_pos {x:Real} (hx: x > 0) (q:ℚ) : x^q > 0 := by
  -- [Exercise solution]
  obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot q
  rw [ratPow_def hx a hb]
  have hr : x.root b > 0 := (root_pos (le_of_lt hx) hb).mpr hx
  exact zpow_pos a hr

/-- Lemma 5.6.9(b) (sum of exponents) / Exercise 5.6.2 -/
theorem Real.ratPow_add {x:Real} (hx: x > 0) (q r:ℚ) : x^(q+r) = x^q * x^r := by
  -- [Exercise solution]
  obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot q
  obtain ⟨c, d, hd, rfl⟩ := Rat.eq_quot r
  have hbd : b * d > 0 := Nat.mul_pos hb hd
  have hq : (a / b : ℚ) = ((a * d : ℤ) / (b * d : ℕ) : ℚ) := by
    push_cast
    field_simp
  have hr : (c / d : ℚ) = ((c * b : ℤ) / (b * d : ℕ) : ℚ) := by
    push_cast
    field_simp
  have hqr : (a / b : ℚ) + (c / d : ℚ) = ((a * d + c * b : ℤ) / (b * d : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hqr, hq, hr, ratPow_def hx (a * d + c * b) hbd, ratPow_def hx (a * d) hbd, ratPow_def hx (c * b) hbd]
  have hroot_ne : x.root (b * d) ≠ 0 := ne_of_gt ((root_pos (le_of_lt hx) hbd).mpr hx)
  exact (zpow_add (x.root (b * d)) (a * d) (c * b) hroot_ne).symm

/-- Lemma 5.6.9(b) (product of exponents) / Exercise 5.6.2 -/
theorem Real.ratPow_ratPow {x:Real} (hx: x > 0) (q r:ℚ) : (x^q)^r = x^(q*r) := by
  -- [Exercise solution]
  obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot q
  obtain ⟨c, d, hd, rfl⟩ := Rat.eq_quot r
  have hbd : b * d > 0 := Nat.mul_pos hb hd
  have hy_pos : x.root b > 0 := (root_pos (le_of_lt hx) hb).mpr hx
  have hxq_pos : (x.root b)^a > 0 := zpow_pos a hy_pos
  set z := x.root (b * d)
  have hz_pos : z > 0 := (root_pos (le_of_lt hx) hbd).mpr hx
  have hz_eq : z = (x.root b).root d := (root_root (le_of_lt hx) hb hd).symm
  have hzd : z^d = x.root b := by
    rw [hz_eq]
    exact pow_of_root (le_of_lt hy_pos) hd
  have hpow_eq : (z^a)^d = (x.root b)^a := by
    calc
      (z^a)^d = (z^a)^(d : ℤ) := (pow_eq_pow (z^a) d).symm
      _ = z^(a * (d : ℤ)) := zpow_mul z a d
      _ = z^((d : ℤ) * a) := by rw [mul_comm]
      _ = (z^(d : ℤ))^a := (zpow_mul z d a).symm
      _ = (z^d)^a := by rw [pow_eq_pow]
      _ = (x.root b)^a := by rw [hzd]
  have hroot_eq : ((x.root b)^a).root d = z^a := by
    rw [← hpow_eq]
    exact root_of_pow (le_of_lt (zpow_pos a hz_pos)) hd
  have hmul_q : (a / b : ℚ) * (c / d : ℚ) = ((a * c : ℤ) / (b * d : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [ratPow_def hx a hb, ratPow_def hxq_pos c hd, hroot_eq, zpow_mul, hmul_q, ratPow_def hx (a * c) hbd]

/-- Lemma 5.6.9(c) / Exercise 5.6.2 -/
theorem Real.ratPow_neg {x:Real} (hx: x > 0) (q:ℚ) : x^(-q) = 1 / x^q := by
  -- [Exercise solution]
  have hpos : x^q > 0 := ratPow_pos hx q
  have hne : x^q ≠ 0 := ne_of_gt hpos
  have hmul : x^(-q) * x^q = 1 := by
    rw [← ratPow_add hx (-q) q, neg_add_cancel]
    have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) := by norm_num
    rw [h0, ratPow_eq_pow hx 0, zpow_zero]
  exact eq_div_of_mul_eq hne hmul

/-- Lemma 5.6.9(d) / Exercise 5.6.2 -/
theorem Real.ratPow_mono {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (h: q > 0) : x > y ↔ x^q > y^q := by
  -- [Exercise solution]
  obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot q
  have ha_pos : a > 0 := by
    have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
    have ha_q : (0 : ℚ) < a := by
      have hmul : (0 : ℚ) < (a / b : ℚ) * b := mul_pos h hb_pos
      have hdiv : (a / b : ℚ) * b = a := by field_simp
      linarith
    exact_mod_cast ha_q
  lift a to ℕ using ha_pos.le with k
  have hk_pos : k > 0 := by exact_mod_cast ha_pos
  rw [ratPow_def hx (k : ℤ) hb, ratPow_def hy (k : ℤ) hb, pow_eq_pow, pow_eq_pow]
  have hrx : x.root b ≥ 0 := root_nonneg (le_of_lt hx) hb
  have hry : y.root b ≥ 0 := root_nonneg (le_of_lt hy) hb
  constructor
  · intro hxy
    have hroot := (root_mono (le_of_lt hx) (le_of_lt hy) hb).mp hxy
    exact pow_gt_pow (x.root b) (y.root b) k hroot hry hk_pos
  · intro hpow
    rw [root_mono (le_of_lt hx) (le_of_lt hy) hb]
    by_contra! hle
    have := pow_ge_pow (y.root b) (x.root b) k hle hrx
    linarith

/-- Lemma 5.6.9(e) (base greater than one) / Exercise 5.6.2 -/
theorem Real.ratPow_mono_of_gt_one {x:Real} (hx: x > 1) {q r:ℚ} : x^q > x^r ↔ q > r := by
  -- [Exercise solution]
  have hx_pos : x > 0 := by linarith
  have hxr_pos : x^r > 0 := ratPow_pos hx_pos r
  have hdiff : ∀ s : ℚ, x^s > 1 ↔ s > 0 := by
    intro s
    obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot s
    have hr_gt : x.root b > 1 := by
      rw [← root_of_one hb]
      exact (root_mono (le_of_lt hx_pos) (by norm_num) hb).mp hx
    rw [ratPow_def hx_pos a hb]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have ha' : 0 ≤ -a := by omega
      lift -a to ℕ using ha' with k hk
      have hk_pos : k > 0 := by omega
      have ha_eq : a = -(k : ℤ) := by omega
      rw [ha_eq, zpow_neg]
      have hpow_gt : (x.root b)^k > 1 := by
        simpa using pow_gt_pow (x.root b) 1 k hr_gt (by norm_num) hk_pos
      have hlt : 1 / (x.root b)^k < 1 := by
        rw [div_lt_one (pow_pos k (by linarith))]
        exact hpow_gt
      have hq_neg : ¬((-(k : ℤ) / b : ℚ) > 0) := by
        have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
        have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
        push_cast
        rw [not_lt]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hb_pos)
      constructor
      · intro hcontr; linarith
      · intro hcontr; exact absurd hcontr hq_neg
    · simp
    · lift a to ℕ using ha.le with k
      have hk_pos : k > 0 := by exact_mod_cast ha
      rw [pow_eq_pow]
      have hpow_gt : (x.root b)^k > 1 := by
        simpa using pow_gt_pow (x.root b) 1 k hr_gt (by norm_num) hk_pos
      have hq_pos : ((k : ℤ) / b : ℚ) > 0 := by
        have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
        have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
        exact div_pos hk_q hb_pos
      exact ⟨fun _ => hq_pos, fun _ => hpow_gt⟩
  have hmul : x^q = x^(q - r) * x^r := by
    rw [← ratPow_add hx_pos (q - r) r, sub_add_cancel]
  rw [hmul]
  have hequiv : x^(q - r) * x^r > x^r ↔ x^(q - r) > 1 := by
    constructor
    · intro h
      by_contra! hle
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hxr_pos)
      linarith
    · intro h
      calc
        x^(q - r) * x^r > 1 * x^r := mul_lt_mul_of_pos_right h hxr_pos
        _ = x^r := one_mul _
  rw [hequiv, hdiff (q - r)]
  constructor <;> intro h <;> linarith

/-- Lemma 5.6.9(e) (base less than one) / Exercise 5.6.2 -/
theorem Real.ratPow_mono_of_lt_one {x:Real} (hx0: 0 < x) (hx: x < 1) {q r:ℚ} : x^q > x^r ↔ q < r := by
  -- [Exercise solution]
  have hxr_pos : x^r > 0 := ratPow_pos hx0 r
  have hdiff : ∀ s : ℚ, x^s > 1 ↔ s < 0 := by
    intro s
    obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot s
    have hr_pos : x.root b > 0 := (root_pos (le_of_lt hx0) hb).mpr hx0
    have hr_lt : x.root b < 1 := by
      rw [← root_of_one hb]
      exact (root_mono (by norm_num) (le_of_lt hx0) hb).mp hx
    rw [ratPow_def hx0 a hb]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have ha' : 0 ≤ -a := by omega
      lift -a to ℕ using ha' with k hk
      have hk_pos : k > 0 := by omega
      have ha_eq : a = -(k : ℤ) := by omega
      rw [ha_eq, zpow_neg]
      have hpow_lt : (x.root b)^k < 1 := by
        simpa using pow_gt_pow 1 (x.root b) k hr_lt (le_of_lt hr_pos) hk_pos
      have hgt : 1 / (x.root b)^k > 1 := by
        rw [gt_iff_lt, one_lt_div (pow_pos k hr_pos)]
        exact hpow_lt
      have hq_neg : (-(k : ℤ) / b : ℚ) < 0 := by
        have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
        have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
        push_cast
        exact div_neg_of_neg_of_pos (by linarith) hb_pos
      exact ⟨fun _ => hq_neg, fun _ => hgt⟩
    · simp
    · lift a to ℕ using ha.le with k
      have hk_pos : k > 0 := by exact_mod_cast ha
      rw [pow_eq_pow]
      have hpow_lt : (x.root b)^k < 1 := by
        simpa using pow_gt_pow 1 (x.root b) k hr_lt (le_of_lt hr_pos) hk_pos
      have hq_not_neg : ¬(((k : ℤ) / b : ℚ) < 0) := by
        have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
        have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
        rw [not_lt]
        exact div_nonneg (le_of_lt hk_q) (le_of_lt hb_pos)
      constructor
      · intro hcontr; linarith
      · intro hcontr; exact absurd hcontr hq_not_neg
  have hmul : x^q = x^(q - r) * x^r := by
    rw [← ratPow_add hx0 (q - r) r, sub_add_cancel]
  rw [hmul]
  have hequiv : x^(q - r) * x^r > x^r ↔ x^(q - r) > 1 := by
    constructor
    · intro h
      by_contra! hle
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hxr_pos)
      linarith
    · intro h
      calc
        x^(q - r) * x^r > 1 * x^r := mul_lt_mul_of_pos_right h hxr_pos
        _ = x^r := one_mul _
  rw [hequiv, hdiff (q - r)]
  constructor <;> intro h <;> linarith

/-- Lemma 5.6.9(f) / Exercise 5.6.2 -/
theorem Real.ratPow_mul {x y:Real} (hx: x > 0) (hy: y > 0) (q:ℚ) : (x*y)^q = x^q * y^q := by
  -- [Exercise solution]
  obtain ⟨a, b, hb, rfl⟩ := Rat.eq_quot q
  rw [ratPow_def (mul_pos hx hy) a hb, ratPow_def hx a hb, ratPow_def hy a hb]
  rw [root_mul (le_of_lt hx) (le_of_lt hy) hb, mul_zpow]

/-- Exercise 5.6.3 -/
theorem Real.pow_even (x:Real) {n:ℕ} (hn: Even n) : x^n ≥ 0 := by
  -- [Exercise solution]
  obtain ⟨k, rfl⟩ := hn
  rw [← pow_add]
  exact mul_self_nonneg (x^k)

/-- Exercise 5.6.5 (a) -/
theorem Real.max_ratPow {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q > 0) :
  max (x^q) (y^q) = (max x y)^q := by
  -- [Exercise solution]
  obtain hxy | hyx := le_total x y
  · have hpow : x^q ≤ y^q := by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_refl _
      · exact le_of_lt ((ratPow_mono hy hx hq).mp hlt)
    rw [max_eq_right hpow, max_eq_right hxy]
  · have hpow : y^q ≤ x^q := by
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact le_refl _
      · exact le_of_lt ((ratPow_mono hx hy hq).mp hlt)
    rw [max_eq_left hpow, max_eq_left hyx]

/-- Exercise 5.6.5 (b) -/
theorem Real.min_ratPow {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q > 0) :
  min (x^q) (y^q) = (min x y)^q := by
  -- [Exercise solution]
  obtain hxy | hyx := le_total x y
  · have hpow : x^q ≤ y^q := by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_refl _
      · exact le_of_lt ((ratPow_mono hy hx hq).mp hlt)
    rw [min_eq_left hpow, min_eq_left hxy]
  · have hpow : y^q ≤ x^q := by
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact le_refl _
      · exact le_of_lt ((ratPow_mono hx hy hq).mp hlt)
    rw [min_eq_right hpow, min_eq_right hyx]

-- Final part of Exercise 5.6.5: state and prove versions of the above lemmas covering the case of negative q.

end Chapter5
