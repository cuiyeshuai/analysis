import Mathlib.Tactic

/-!
# Analysis I, Section 4.3: Absolute value and exponentiation

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Basic properties of absolute value and exponentiation on the rational numbers (here we use the
  Mathlib rational numbers {lean}`ℚ` rather than the Section 4.2 rational numbers).

Note: to avoid notational conflict, we are using the standard Mathlib definitions of absolute
value and exponentiation.  As such, it is possible to solve several of the exercises here rather
easily using the Mathlib API for these operations.  However, the spirit of the exercises is to
solve these instead using the API provided in this section, as well as more basic Mathlib API for
the rational numbers that does not reference either absolute value or exponentiation.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/


/--
  This definition needs to be made outside of the Section 4.3 namespace for technical reasons.
-/
def Rat.Close (ε : ℚ) (x y:ℚ) := |x-y| ≤ ε


namespace Section_4_3

/-- Definition 4.3.1 (Absolute value) -/
abbrev abs (x:ℚ) : ℚ := if x > 0 then x else (if x < 0 then -x else 0)

/-- Definition 4.3.1 (Absolute value) (positive case) -/
theorem abs_of_pos {x: ℚ} (hx: 0 < x) : abs x = x := by grind

/-- Definition 4.3.1 (Absolute value) (negative case) -/
theorem abs_of_neg {x: ℚ} (hx: x < 0) : abs x = -x := by grind

/-- Definition 4.3.1 (Absolute value) (zero case) -/
theorem abs_of_zero : abs 0 = 0 := rfl

/--
  (Not from textbook) This definition of absolute value agrees with the Mathlib one.
  Henceforth we use the Mathlib absolute value.
-/
theorem abs_eq_abs (x: ℚ) : abs x = |x| := by
  -- [Exercise solution]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, _root_.abs_of_neg hx]
  · rw [abs_of_zero, _root_.abs_zero]
  · rw [abs_of_pos hx, _root_.abs_of_pos hx]

abbrev dist (x y : ℚ) := |x - y|

/--
  Definition 4.3.2 (Distance).
  We avoid the Mathlib notion of distance here because it is real-valued.
-/
theorem dist_eq (x y: ℚ) : dist x y = |x-y| := rfl

/-- Proposition 4.3.3(a) (non-negativity) / Exercise 4.3.1 -/
theorem abs_nonneg (x: ℚ) : |x| ≥ 0 := by
  -- [Exercise solution]
  rw [← abs_eq_abs]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]; linarith
  · rw [abs_of_zero]
  · rw [abs_of_pos hx]; linarith

/-- Proposition 4.3.3(a) (vanishing iff zero) / Exercise 4.3.1 -/
theorem abs_eq_zero_iff (x: ℚ) : |x| = 0 ↔ x = 0 := by
  -- [Exercise solution]
  constructor
  · intro h
    rw [← abs_eq_abs] at h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx] at h; linarith
    · rfl
    · rw [abs_of_pos hx] at h; linarith
  · intro h
    rw [h, ← abs_eq_abs, abs_of_zero]

/-- Proposition 4.3.3(b) / Exercise 4.3.1 -/
theorem abs_add (x y:ℚ) : |x + y| ≤ |x| + |y| := by
  -- [Exercise solution]
  have bound (z : ℚ) : -|z| ≤ z ∧ z ≤ |z| := by
    rw [← abs_eq_abs]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [abs_of_neg hz]; constructor <;> linarith
    · rw [abs_of_zero]; constructor <;> linarith
    · rw [abs_of_pos hz]; constructor <;> linarith
  have ⟨hx1, hx2⟩ := bound x
  have ⟨hy1, hy2⟩ := bound y
  rw [← abs_eq_abs]
  rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy
  · rw [abs_of_neg hxy]; linarith
  · rw [hxy, abs_of_zero]
    have hx0 := abs_nonneg x
    have hy0 := abs_nonneg y
    linarith
  · rw [abs_of_pos hxy]; linarith

/-- Proposition 4.3.3(c) (two-sided bound) / Exercise 4.3.1 -/
theorem abs_le_iff (x y:ℚ) : -y ≤ x ∧ x ≤ y ↔ |x| ≤ y := by
  -- [Exercise solution]
  rw [← abs_eq_abs]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    constructor
    · rintro ⟨h1, _⟩; linarith
    · intro h; constructor <;> linarith
  · rw [abs_of_zero]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h; constructor <;> linarith
  · rw [abs_of_pos hx]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h; constructor <;> linarith

/-- Proposition 4.3.3(c) (bounded by own absolute value) / Exercise 4.3.1 -/
theorem le_abs (x:ℚ) : -|x| ≤ x ∧ x ≤ |x| := by
  -- [Exercise solution]
  exact (abs_le_iff x |x|).mpr (le_refl |x|)

/-- Proposition 4.3.3(d) (multiplicativity) / Exercise 4.3.1 -/
theorem abs_mul (x y:ℚ) : |x * y| = |x| * |y| := by
  -- [Exercise solution]
  simp only [← abs_eq_abs]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
      rw [abs_of_pos hxy, abs_of_neg hx, abs_of_neg hy]; ring
    · rw [mul_zero, abs_of_zero]; ring
    · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
      rw [abs_of_neg hxy, abs_of_neg hx, abs_of_pos hy]; ring
  · rw [zero_mul, abs_of_zero]; ring
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
      rw [abs_of_neg hxy, abs_of_pos hx, abs_of_neg hy]; ring
    · rw [mul_zero, abs_of_zero]; ring
    · have hxy : 0 < x * y := mul_pos hx hy
      rw [abs_of_pos hxy, abs_of_pos hx, abs_of_pos hy]

/-- Proposition 4.3.3(d) (negation) / Exercise 4.3.1 -/
theorem abs_neg (x:ℚ) : |-x| = |x| := by
  -- [Exercise solution]
  simp only [← abs_eq_abs]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := by linarith
    rw [abs_of_pos hnx, abs_of_neg hx]
  · rw [neg_zero]
  · have hnx : -x < 0 := by linarith
    rw [abs_of_neg hnx, abs_of_pos hx]; ring

/-- Proposition 4.3.3(e) (non-negativity) / Exercise 4.3.1 -/
theorem dist_nonneg (x y:ℚ) : dist x y ≥ 0 := by
  -- [Exercise solution]
  rw [dist_eq]
  exact abs_nonneg (x - y)

/-- Proposition 4.3.3(e) (vanishing iff equal) / Exercise 4.3.1 -/
theorem dist_eq_zero_iff (x y:ℚ) : dist x y = 0 ↔ x = y := by
  -- [Exercise solution]
  rw [dist_eq, abs_eq_zero_iff]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Proposition 4.3.3(f) / Exercise 4.3.1 -/
theorem dist_symm (x y:ℚ) : dist x y = dist y x := by
  -- [Exercise solution]
  rw [dist_eq, dist_eq]
  have h : x - y = -(y - x) := by ring
  rw [h, abs_neg]

/-- Proposition 4.3.3(g) / Exercise 4.3.1 -/
theorem dist_le (x y z:ℚ) : dist x z ≤ dist x y + dist y z := by
  -- [Exercise solution]
  rw [dist_eq, dist_eq, dist_eq]
  have h : x - z = (x - y) + (y - z) := by ring
  rw [h]
  exact abs_add (x - y) (y - z)

/--
  Definition 4.3.4 (eps-closeness).  In the text the notion is undefined for ε zero or negative,
  but it is more convenient in Lean to assign a "junk" definition in this case.  But this also
  allows some relaxations of hypotheses in the lemmas that follow.
-/
theorem close_iff (ε x y:ℚ): ε.Close x y ↔ |x - y| ≤ ε := by rfl

/-- Examples 4.3.6 (a) -/
example : (0.1:ℚ).Close (0.99:ℚ) (1.01:ℚ) := by
  -- [Exercise solution]
  rw [close_iff, ← abs_eq_abs, abs_of_neg (by norm_num)]
  norm_num

/-- Examples 4.3.6 (b) -/
example : ¬ (0.01:ℚ).Close (0.99:ℚ) (1.01:ℚ) := by
  -- [Exercise solution]
  rw [close_iff, ← abs_eq_abs, abs_of_neg (by norm_num)]
  norm_num

/-- Examples 4.3.6 (c) -/
example (ε : ℚ) (hε : ε > 0) : ε.Close 2 2 := by
  -- [Exercise solution]
  rw [close_iff]
  have h : (2 : ℚ) - 2 = 0 := by norm_num
  rw [h, ← abs_eq_abs, abs_of_zero]
  linarith

theorem close_refl (x:ℚ) : (0:ℚ).Close x x := by
  -- [Exercise solution]
  rw [close_iff, sub_self, ← abs_eq_abs, abs_of_zero]

/-- Proposition 4.3.7(a) / Exercise 4.3.2 -/
theorem eq_if_close (x y:ℚ) : x = y ↔ ∀ ε:ℚ, ε > 0 → ε.Close x y := by
  -- [Exercise solution]
  constructor
  · intro h ε hε
    rw [h, close_iff, sub_self, ← abs_eq_abs, abs_of_zero]
    linarith
  · intro h
    by_contra hne
    have hpos : |x - y| > 0 := by
      have h0 := abs_nonneg (x - y)
      have hne0 : |x - y| ≠ 0 := by
        intro habs
        rw [abs_eq_zero_iff] at habs
        exact hne (sub_eq_zero.mp habs)
      exact lt_of_le_of_ne h0 (Ne.symm hne0)
    let ε := |x - y| / 2
    have hε : ε > 0 := by dsimp [ε]; linarith
    have hclose := h ε hε
    rw [close_iff] at hclose
    dsimp [ε] at hclose
    linarith

/-- Proposition 4.3.7(b) / Exercise 4.3.2 -/
theorem close_symm (ε x y:ℚ) : ε.Close x y ↔ ε.Close y x := by
  -- [Exercise solution]
  rw [close_iff, close_iff]
  have h : x - y = -(y - x) := by ring
  rw [h, abs_neg]

/-- Proposition 4.3.7(c) / Exercise 4.3.2 -/
theorem close_trans {ε δ x y z:ℚ} (hxy: ε.Close x y) (hyz: δ.Close y z) :
    (ε + δ).Close x z := by
  -- [Exercise solution]
  rw [close_iff] at hxy hyz ⊢
  calc
    |x - z| = |(x - y) + (y - z)| := by ring_nf
    _ ≤ |x - y| + |y - z| := abs_add _ _
    _ ≤ ε + δ := add_le_add hxy hyz

/-- Proposition 4.3.7(d) (addition) / Exercise 4.3.2 -/
theorem add_close {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε + δ).Close (x+z) (y+w) := by
  -- [Exercise solution]
  rw [close_iff] at hxy hzw ⊢
  calc
    |(x + z) - (y + w)| = |(x - y) + (z - w)| := by ring_nf
    _ ≤ |x - y| + |z - w| := abs_add _ _
    _ ≤ ε + δ := add_le_add hxy hzw

/-- Proposition 4.3.7(d) (subtraction) / Exercise 4.3.2 -/
theorem sub_close {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε + δ).Close (x-z) (y-w) := by
  -- [Exercise solution]
  rw [close_iff] at hxy hzw ⊢
  calc
    |(x - z) - (y - w)| = |(x - y) + -(z - w)| := by ring_nf
    _ ≤ |x - y| + |-(z - w)| := abs_add _ _
    _ = |x - y| + |z - w| := by rw [abs_neg]
    _ ≤ ε + δ := add_le_add hxy hzw

/-- Proposition 4.3.7(e) / Exercise 4.3.2, slightly strengthened -/
theorem close_mono {ε ε' x y:ℚ} (hxy: ε.Close x y) (hε: ε' ≥  ε) :
    ε'.Close x y := by
  -- [Exercise solution]
  rw [close_iff] at hxy ⊢
  linarith

/-- Proposition 4.3.7(f) / Exercise 4.3.2 -/
theorem close_between {ε x y z w:ℚ} (hxy: ε.Close x y) (hxz: ε.Close x z)
  (hbetween: (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) : ε.Close x w := by
  -- [Exercise solution]
  rw [close_iff, ← abs_le_iff] at hxy hxz ⊢
  rcases hbetween with ⟨hyw, hwz⟩ | ⟨hzw, hwy⟩
  · constructor <;> linarith
  · constructor <;> linarith

/-- Proposition 4.3.7(g) / Exercise 4.3.2 -/
theorem close_mul_right {ε x y z:ℚ} (hxy: ε.Close x y) :
    (ε*|z|).Close (x * z) (y * z) := by
  -- [Exercise solution]
  rw [close_iff] at hxy ⊢
  calc
    |x * z - y * z| = |(x - y) * z| := by ring_nf
    _ = |x - y| * |z| := abs_mul _ _
    _ ≤ ε * |z| := mul_le_mul_of_nonneg_right hxy (abs_nonneg z)

/-- Proposition 4.3.7(h) / Exercise 4.3.2 -/
theorem close_mul_mul {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε*|z|+δ*|x|+ε*δ).Close (x * z) (y * w) := by
  -- The proof is written to follow the structure of the original text, though
  -- non-negativity of ε and δ are implied and don't need to be provided as
  -- explicit hypotheses.
  have hε : ε ≥ 0 := le_trans (abs_nonneg _) hxy
  set a := y-x
  have ha : y = x + a := by grind
  have haε: |a| ≤ ε := by rwa [close_symm, close_iff] at hxy
  set b := w-z
  have hb : w = z + b := by grind
  have hbδ: |b| ≤ δ := by rwa [close_symm, close_iff] at hzw
  have : y*w = x * z + a * z + x * b + a * b := by grind
  rw [close_symm, close_iff]
  calc
    _ = |a * z + b * x + a * b| := by grind
    _ ≤ |a * z + b * x| + |a * b| := abs_add _ _
    _ ≤ |a * z| + |b * x| + |a * b| := by grind [abs_add]
    _ = |a| * |z| + |b| * |x| + |a| * |b| := by grind [abs_mul]
    _ ≤ _ := by gcongr

/-- This variant of Proposition 4.3.7(h) was not in the textbook, but can be useful
in some later exercises. -/
theorem close_mul_mul' {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε*|z|+δ*|y|).Close (x * z) (y * w) := by
  -- [Exercise solution]
  rw [close_iff] at hxy hzw ⊢
  calc
    |x * z - y * w| = |(x - y) * z + y * (z - w)| := by ring_nf
    _ ≤ |(x - y) * z| + |y * (z - w)| := abs_add _ _
    _ = |x - y| * |z| + |y| * |z - w| := by rw [abs_mul, abs_mul]
    _ ≤ ε * |z| + |y| * δ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hxy (abs_nonneg z)
      · exact mul_le_mul_of_nonneg_left hzw (abs_nonneg y)
    _ = ε * |z| + δ * |y| := by ring

/-- Definition 4.3.9 (exponentiation) (base case).  Here we use the Mathlib definition. -/
lemma pow_zero (x:ℚ) : x^0 = 1 := _root_.pow_zero x

example : (0:ℚ)^0 = 1 := pow_zero 0

/-- Definition 4.3.9 (exponentiation) (inductive step).  Here we use the Mathlib definition. -/
lemma pow_succ (x:ℚ) (n:ℕ) : x^(n+1) = x^n * x := _root_.pow_succ x n

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (exponent sum) / Exercise 4.3.3 -/
theorem pow_add (x:ℚ) (m n:ℕ) : x^n * x^m = x^(n+m) := by
  -- [Exercise solution]
  induction m with
  | zero => rw [pow_zero, mul_one, add_zero]
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← pow_succ, add_assoc]

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (exponent product) / Exercise 4.3.3 -/
theorem pow_mul (x:ℚ) (m n:ℕ) : (x^n)^m = x^(n*m) := by
  -- [Exercise solution]
  induction m with
  | zero => rw [pow_zero, mul_zero, pow_zero]
  | succ m ih => rw [pow_succ, ih, pow_add, mul_add, mul_one]

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (product base) / Exercise 4.3.3 -/
theorem mul_pow (x y:ℚ) (n:ℕ) : (x*y)^n = x^n * y^n := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    ring

/-- Proposition 4.3.10(b) (Properties of exponentiation, I) / Exercise 4.3.3 -/
theorem pow_eq_zero (x:ℚ) (n:ℕ) (hn : 0 < n) : x^n = 0 ↔ x = 0 := by
  -- [Exercise solution]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [pow_succ, pow_zero, one_mul]
    · rw [pow_succ, mul_eq_zero, ih hn', or_self]

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (non-negativity) / Exercise 4.3.3 -/
theorem pow_nonneg {x:ℚ} (n:ℕ) (hx: x ≥ 0) : x^n ≥ 0 := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero]; norm_num
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih hx

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (positivity) / Exercise 4.3.3 -/
theorem pow_pos {x:ℚ} (n:ℕ) (hx: x > 0) : x^n > 0 := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero]; norm_num
  | succ n ih => rw [pow_succ]; exact mul_pos ih hx

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (monotonicity) / Exercise 4.3.3 -/
theorem pow_ge_pow (x y:ℚ) (n:ℕ) (hxy: x ≥ y) (hy: y ≥ 0) : x^n ≥ y^n := by
  -- [Exercise solution]
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hxy hy (pow_nonneg n (by linarith))

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (strict inequality) / Exercise 4.3.3 -/
theorem pow_gt_pow (x y:ℚ) (n:ℕ) (hxy: x > y) (hy: y ≥ 0) (hn: n > 0) : x^n > y^n := by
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

/-- Proposition 4.3.10(d) (Properties of exponentiation, I) / Exercise 4.3.3 -/
theorem pow_abs (x:ℚ) (n:ℕ) : |x|^n = |x^n| := by
  -- [Exercise solution]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← abs_eq_abs, abs_of_pos (by norm_num)]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, abs_mul]

/--
  Definition 4.3.11 (Exponentiation to a negative number).
  Here we use the Mathlib notion of integer exponentiation
-/
theorem zpow_neg (x:ℚ) (n:ℕ) : x^(-(n:ℤ)) = 1/(x^n) := by simp

example (x:ℚ): x^(-3:ℤ) = 1/(x^3) := zpow_neg x 3

example (x:ℚ): x^(-3:ℤ) = 1/(x*x*x) := by convert zpow_neg x 3; ring

theorem pow_eq_zpow (x:ℚ) (n:ℕ): x^(n:ℤ) = x^n := zpow_natCast x n

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (exponent sum) / Exercise 4.3.4 -/
theorem zpow_add (x:ℚ) (n m:ℤ) (hx: x ≠ 0): x^n * x^m = x^(n+m) := by
  -- [Exercise solution]
  have hpow_ne : ∀ k : ℕ, x ^ k ≠ 0 := fun k => by
    cases k with
    | zero => rw [pow_zero]; norm_num
    | succ k => rw [ne_eq, pow_eq_zero _ _ (Nat.succ_pos k)]; exact hx
  have aux : ∀ (a b : ℕ), x ^ (a : ℤ) * x ^ (-(b : ℤ)) = x ^ ((a : ℤ) - (b : ℤ)) := by
    intro a b
    rw [pow_eq_zpow, zpow_neg]
    rcases le_or_gt b a with hba | hab
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hba
      have h1 : ((c + b : ℕ) : ℤ) - (b : ℤ) = (c : ℤ) := by omega
      rw [h1, pow_eq_zpow, ← pow_add]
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
    rw [pow_eq_zpow, pow_eq_zpow, ← Nat.cast_add, pow_eq_zpow, pow_add]
  · lift n to ℕ using hn
    have hm' : 0 ≤ -m := by omega
    lift -m to ℕ using hm' with b hb
    have hm_eq : m = -(b : ℤ) := by omega
    rw [hm_eq, ← sub_eq_add_neg]
    exact aux n b
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    lift m to ℕ using hm
    rw [hn_eq, mul_comm, add_comm, ← sub_eq_add_neg]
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

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (exponent product) / Exercise 4.3.4 -/
theorem zpow_mul (x:ℚ) (n m:ℤ) : (x^n)^m = x^(n*m) := by
  -- [Exercise solution]
  have one_pow_nat : ∀ k : ℕ, (1 : ℚ) ^ k = 1 := fun k => by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ, ih, mul_one]
  have one_div_pow_nat : ∀ (z : ℚ) (b : ℕ), (1 / z) ^ b = 1 / (z ^ b) := fun z b => by
    induction b with
    | zero => rw [pow_zero, pow_zero, div_one]
    | succ b ih =>
      rw [pow_succ, pow_succ, ih]
      ring
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : ∀ k : ℤ, (0 : ℚ) ^ k = if k = 0 then 1 else 0 := by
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
        rw [pow_eq_zpow, (pow_eq_zero 0 a ha_pos).mpr rfl]
        simp [show a ≠ 0 by omega]
    rw [hzero n]
    split_ifs with hn
    · subst hn
      rw [zero_mul, hzero 0]
      simp only [↓reduceIte]
      rcases le_or_gt 0 m with hm | hm
      · lift m to ℕ using hm
        rw [pow_eq_zpow, one_pow_nat]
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
      rw [pow_eq_zpow, pow_eq_zpow, ← Nat.cast_mul, pow_eq_zpow, pow_mul]
    · lift n to ℕ using hn
      have hm' : 0 ≤ -m := by omega
      lift -m to ℕ using hm' with b hb
      have hm_eq : m = -(b : ℤ) := by omega
      have hnm : (n : ℤ) * m = -((n * b : ℕ) : ℤ) := by rw [hm_eq]; push_cast; ring
      rw [hnm, pow_eq_zpow, hm_eq, zpow_neg, zpow_neg, pow_mul]
    · have hn' : 0 ≤ -n := by omega
      lift -n to ℕ using hn' with a ha
      have hn_eq : n = -(a : ℤ) := by omega
      lift m to ℕ using hm
      have hnm : n * (m : ℤ) = -((a * m : ℕ) : ℤ) := by rw [hn_eq]; push_cast; ring
      rw [hnm, hn_eq, zpow_neg, pow_eq_zpow, one_div_pow_nat, pow_mul, zpow_neg]
    · have hn' : 0 ≤ -n := by omega
      have hm' : 0 ≤ -m := by omega
      lift -n to ℕ using hn' with a ha
      lift -m to ℕ using hm' with b hb
      have hn_eq : n = -(a : ℤ) := by omega
      have hm_eq : m = -(b : ℤ) := by omega
      have hnm : n * m = ((a * b : ℕ) : ℤ) := by rw [hn_eq, hm_eq]; push_cast; ring
      rw [hnm, hn_eq, hm_eq, zpow_neg, zpow_neg, one_div_pow_nat, pow_mul, pow_eq_zpow, one_div_one_div]

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (product base) / Exercise 4.3.4 -/
theorem mul_zpow (x y:ℚ) (n:ℤ) : (x*y)^n = x^n * y^n := by
  -- [Exercise solution]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_zpow, pow_eq_zpow, pow_eq_zpow, mul_pow]
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_neg, zpow_neg, mul_pow]
    ring

/-- Proposition 4.3.12(b) (Properties of exponentiation, II) (positivity) / Exercise 4.3.4 -/
theorem zpow_pos {x:ℚ} (n:ℤ) (hx: x > 0) : x^n > 0 := by
  -- [Exercise solution]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_zpow]
    exact pow_pos n hx
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg]
    exact one_div_pos.mpr (pow_pos a hx)

/-- Proposition 4.3.12(b) (Properties of exponentiation, II) (monotonicity) / Exercise 4.3.4 -/
theorem zpow_ge_zpow {x y:ℚ} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n > 0): x^n ≥ y^n := by
  -- [Exercise solution]
  lift n to ℕ using hn.le
  rw [pow_eq_zpow, pow_eq_zpow]
  exact pow_ge_pow x y n hxy (le_of_lt hy)

theorem zpow_ge_zpow_ofneg {x y:ℚ} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n < 0) : x^n ≤ y^n := by
  -- [Exercise solution]
  have hn' : 0 ≤ -n := by omega
  lift -n to ℕ using hn' with a ha
  have hn_eq : n = -(a : ℤ) := by omega
  rw [hn_eq, zpow_neg, zpow_neg]
  exact one_div_le_one_div_of_le (pow_pos a hy) (pow_ge_pow x y a hxy (le_of_lt hy))

/-- Proposition 4.3.12(c) (Properties of exponentiation, II) / Exercise 4.3.4 -/
theorem zpow_inj {x y:ℚ} {n:ℤ} (hx: x > 0) (hy : y > 0) (hn: n ≠ 0) (hxy: x^n = y^n) : x = y := by
  -- [Exercise solution]
  have ne_of_lt : ∀ {a b : ℚ}, 0 < a → a < b → a ^ n ≠ b ^ n := by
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
      rw [pow_eq_zpow, pow_eq_zpow] at heq
      linarith
  rcases lt_trichotomy x y with h | rfl | h
  · exact absurd hxy (ne_of_lt hx h)
  · rfl
  · exact absurd hxy.symm (ne_of_lt hy h)

/-- Proposition 4.3.12(d) (Properties of exponentiation, II) / Exercise 4.3.4 -/
theorem zpow_abs (x:ℚ) (n:ℤ) : |x|^n = |x^n| := by
  -- [Exercise solution]
  have abs_one_div : ∀ z : ℚ, 1 / |z| = |1 / z| := by
    intro z
    simp only [← abs_eq_abs]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hinv : 1 / z < 0 := one_div_neg.mpr hz
      rw [abs_of_neg hz, abs_of_neg hinv]
      ring
    · rw [abs_of_zero, div_zero, abs_of_zero]
    · have hinv : 0 < 1 / z := one_div_pos.mpr hz
      rw [abs_of_pos hz, abs_of_pos hinv]
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [pow_eq_zpow, pow_eq_zpow, pow_abs]
  · have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with a ha
    have hn_eq : n = -(a : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_neg, pow_abs, abs_one_div]

/-- Exercise 4.3.5 -/
theorem two_pow_geq (N:ℕ) : 2^N ≥ N := by
  -- [Exercise solution]
  induction N with
  | zero => rw [Nat.pow_zero]; omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.pow_succ, Nat.pow_zero]; omega
    · rw [Nat.pow_succ]; omega
