import Mathlib.Tactic

/-!
# Analysis I, Section 4.4: gaps in the rational numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Irrationality of √2, and related facts about the rational numbers

Many of the results here can be established more quickly by relying more heavily on the Mathlib
API; one can set oneself the exercise of doing so.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

/-- Proposition 4.4.1 (Interspersing of integers by rationals) / Exercise 4.4.1 -/
theorem Rat.between_int (x:ℚ) : ∃! n:ℤ, n ≤ x ∧ x < n+1 := by
  -- [Exercise solution]
  use ⌊x⌋
  constructor
  . exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  . intro m ⟨hm1, hm2⟩
    have h1 : (m : ℚ) < (⌊x⌋ : ℚ) + 1 := lt_of_le_of_lt hm1 (Int.lt_floor_add_one x)
    have h2 : (⌊x⌋ : ℚ) < (m : ℚ) + 1 := lt_of_le_of_lt (Int.floor_le x) hm2
    norm_cast at h1 h2
    omega

theorem Nat.exists_gt (x:ℚ) : ∃ n:ℕ, n > x := by
  -- [Exercise solution]
  obtain ⟨m, ⟨_, hm2⟩, -⟩ := Rat.between_int x
  use (m + 1).toNat
  have hle : (m + 1 : ℚ) ≤ ((m + 1).toNat : ℚ) := by
    norm_cast
    exact Int.self_le_toNat (m + 1)
  linarith

/-- Proposition 4.4.3 (Interspersing of rationals) -/
theorem Rat.exists_between_rat {x y:ℚ} (h: x < y) : ∃ z:ℚ, x < z ∧ z < y := by
  -- This proof is written to follow the structure of the original text.
  -- The reader is encouraged to find shorter proofs, for instance
  -- using Mathlib's `linarith` tactic.
  use (x+y)/2
  have h' : x/2 < y/2 := by
    rw [show x/2 = x*(1/2) by ring, show y/2 = y*(1/2) by ring]
    apply mul_lt_mul_of_pos_right h; positivity
  constructor
  . convert add_lt_add_right h' (x/2) using 1 <;> ring
  convert add_lt_add_right h' (y/2) using 1 <;> ring

/-- Exercise 4.4.2 (a) -/
theorem Nat.no_infinite_descent : ¬ ∃ a:ℕ → ℕ, ∀ n, a (n+1) < a n := by
  -- [Exercise solution]
  intro ⟨a, ha⟩
  have hbound (n : ℕ) : a n + n ≤ a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : a (n + 1) < a n := ha n
      omega
  have hcontra := hbound (a 0 + 1)
  omega

/-- Exercise 4.4.2 (b) -/
def Int.infinite_descent : Decidable (∃ a:ℕ → ℤ, ∀ n, a (n+1) < a n) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isTrue
  use fun n ↦ -(n : ℤ)
  intro n
  dsimp
  omega

/-- Exercise 4.4.2 (b') -/
def Rat.pos_infinite_descent : Decidable (∃ a:ℕ → {x: ℚ // 0 < x}, ∀ n, a (n+1) < a n) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isTrue
  use fun n ↦ ⟨1 / ((n : ℚ) + 1), by positivity⟩
  intro n
  change (1 : ℚ) / (((n + 1 : ℕ) : ℚ) + 1) < 1 / ((n : ℚ) + 1)
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

#check even_iff_exists_two_mul
#check odd_iff_exists_bit1

theorem Nat.even_or_odd'' (n:ℕ) : Even n ∨ Odd n := by
  -- [Exercise solution]
  induction n with
  | zero =>
    left
    rw [even_iff_exists_two_mul]
    use 0
    rfl
  | succ n ih =>
    obtain hn | hn := ih
    . right
      rw [even_iff_exists_two_mul] at hn
      obtain ⟨k, rfl⟩ := hn
      rw [odd_iff_exists_bit1]
      use k
    . left
      rw [odd_iff_exists_bit1] at hn
      obtain ⟨k, rfl⟩ := hn
      rw [even_iff_exists_two_mul]
      use k + 1
      ring

theorem Nat.not_even_and_odd (n:ℕ) : ¬ (Even n ∧ Odd n) := by
  -- [Exercise solution]
  intro ⟨heven, hodd⟩
  rw [even_iff_exists_two_mul] at heven
  rw [odd_iff_exists_bit1] at hodd
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, hm⟩ := hodd
  omega

#check Nat.rec

/-- Proposition 4.4.4 / Exercise 4.4.3  -/
theorem Rat.not_exist_sqrt_two : ¬ ∃ x:ℚ, x^2 = 2 := by
  -- This proof is written to follow the structure of the original text.
  by_contra h; obtain ⟨x, hx⟩ := h
  have hnon : x ≠ 0 := by aesop
  wlog hpos : x > 0
  . apply this _ _ _ (show -x>0 by simp; order) <;> grind
  have hrep : ∃ p q:ℕ, p > 0 ∧ q > 0 ∧ p^2 = 2*q^2 := by
    use x.num.toNat, x.den
    observe hnum_pos : x.num > 0
    observe hden_pos : x.den > 0
    refine ⟨ by simp [hpos], hden_pos, ?_ ⟩
    rw [←num_div_den x] at hx; field_simp at hx
    have hnum_cast : x.num = x.num.toNat := Int.eq_natCast_toNat.mpr (by positivity)
    rw [hnum_cast] at hx; norm_cast at hx; grind
  set P : ℕ → Prop := fun p ↦ p > 0 ∧ ∃ q > 0, p^2 = 2*q^2
  have hP : ∃ p, P p := by aesop
  have hiter (p:ℕ) (hPp: P p) : ∃ q, q < p ∧ P q := by
    obtain hp | hp := p.even_or_odd''
    . rw [even_iff_exists_two_mul] at hp
      obtain ⟨ k, rfl ⟩ := hp
      obtain ⟨q, hpos, hq⟩ := hPp.2
      have : q^2 = 2 * k^2 := by linarith
      use q; constructor
      . -- [Exercise solution]
        have hk : k > 0 := by linarith [hPp.1]
        by_contra! hle
        nlinarith
      exact ⟨ hpos, k, by linarith [hPp.1], this ⟩
    have h1 : Odd (p^2) := by
      -- [Exercise solution]
      rw [odd_iff_exists_bit1] at hp ⊢
      obtain ⟨k, rfl⟩ := hp
      use 2 * k^2 + 2 * k
      ring
    have h2 : Even (p^2) := by
      obtain ⟨q, hpos, hq⟩ := hPp.2
      rw [even_iff_exists_two_mul]
      use q^2
    observe : ¬(Even (p ^ 2) ∧ Odd (p ^ 2))
    tauto
  classical
  set f : ℕ → ℕ := fun p ↦ if hPp: P p then (hiter p hPp).choose else 0
  have hf (p:ℕ) (hPp: P p) : (f p < p) ∧ P (f p) := by
    simp [f, hPp]; exact (hiter p hPp).choose_spec
  obtain ⟨p, hP⟩ := hP
  set a : ℕ → ℕ := Nat.rec p (fun n p ↦ f p)
  have ha (n:ℕ) : P (a n) := by
    induction n with
    | zero => exact hP
    | succ n ih => exact (hf _ ih).2
  have hlt (n:ℕ) : a (n+1) < a n := by
    have : a (n+1) = f (a n) := n.rec_add_one p (fun n p ↦ f p)
    rw [this]; exact (hf _ (ha n)).1
  exact Nat.no_infinite_descent ⟨ a, hlt ⟩


/-- Proposition 4.4.5 -/
theorem Rat.exist_approx_sqrt_two {ε:ℚ} (hε:ε>0) : ∃ x ≥ (0:ℚ), x^2 < 2 ∧ 2 < (x+ε)^2 := by
  -- This proof is written to follow the structure of the original text.
  by_contra! h
  have (n:ℕ): (n*ε)^2 < 2 := by
    induction n with
    | zero => simp
    | succ n hn =>
      simp [add_mul]
      apply lt_of_le_of_ne (h (n*ε) (by positivity) hn)
      have := not_exist_sqrt_two
      aesop
  obtain ⟨n, hn⟩ := Nat.exists_gt (2/ε)
  rw [gt_iff_lt, div_lt_iff₀', mul_comm, ←sq_lt_sq₀] at hn <;> try positivity
  grind

/-- Example 4.4.6 -/
example :
  let ε:ℚ := 1/1000
  let x:ℚ := 1414/1000
  x^2 < 2 ∧ 2 < (x+ε)^2 := by norm_num
