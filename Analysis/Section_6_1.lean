import Mathlib.Tactic
import Analysis.Section_5_1
import Analysis.Section_5_3
import Analysis.Section_5_epilogue

/-!
# Analysis I, Section 6.1: Convergence and limit laws

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of $`ε`-closeness, $`ε`-steadiness, and their eventual counterparts.
- Notion of a Cauchy sequence, convergent sequence, and bounded sequence of reals.

-/


/- Definition 6.1.1 (Distance).  Here we use the Mathlib distance. -/
#check Real.dist_eq

abbrev Real.Close (ε x y : ℝ) : Prop := dist x y ≤ ε

/--
  Definition 6.1.2 (ε-close). This is similar to the previous notion of ε-closeness, but where
  all quantities are real instead of rational.
-/
theorem Real.close_def (ε x y : ℝ) : ε.Close x y ↔ dist x y ≤ ε := by rfl

namespace Chapter6

/--
  Definition 6.1.3 (Sequence). This is similar to the Chapter 5 sequence, except that now the
  sequence is real-valued. As with Chapter 5, we start sequences from 0 by default.
-/
@[ext]
structure Sequence where
  m : ℤ
  seq : ℤ → ℝ
  vanish : ∀ n < m, seq n = 0

/-- Sequences can be thought of as functions from {lean}`ℤ` to {lean}`ℝ`. -/
instance Sequence.instCoeFun : CoeFun Sequence (fun _ ↦ ℤ → ℝ) where
  coe a := a.seq

@[coe]
abbrev Sequence.ofNatFun (a:ℕ → ℝ) : Sequence :=
 {
    m := 0
    seq n := if n ≥ 0 then a n.toNat else 0
    vanish := by simp_all
 }

/-- Functions from {lean}`ℕ` to {lean}`ℝ` can be thought of as sequences. -/
instance Sequence.instCoe : Coe (ℕ → ℝ) Sequence where
  coe := ofNatFun

abbrev Sequence.mk' (m:ℤ) (a: { n // n ≥ m } → ℝ) : Sequence where
  m := m
  seq n := if h : n ≥ m then a ⟨n, h⟩ else 0
  vanish := by simp_all

lemma Sequence.eval_mk {n m:ℤ} (a: { n // n ≥ m } → ℝ) (h: n ≥ m) :
    (Sequence.mk' m a) n = a ⟨ n, h ⟩ := by simp [h]

@[simp]
lemma Sequence.eval_coe (n:ℕ) (a: ℕ → ℝ) : (a:Sequence) n = a n := by simp

/--
  {given -show}`n₁, n₀`
  {lean}`a.from n₁` starts {lean}`a : Sequence` from {name}`n₁`.  It is intended for use when {lean}`n₁ ≥ n₀`, but returns
  the "junk" value of the original sequence {name}`a` otherwise.
-/
abbrev Sequence.from (a:Sequence) (m₁:ℤ) : Sequence := mk' (max a.m m₁) (a ↑·)

lemma Sequence.from_eval (a:Sequence) {m₁ n:ℤ} (hn: n ≥ m₁) :
  (a.from m₁) n = a n := by
  simp [hn]; intros; symm; solve_by_elim [a.vanish]

end Chapter6

/-- Definition 6.1.3 (ε-steady) -/
abbrev Real.Steady (ε: ℝ) (a: Chapter6.Sequence) : Prop :=
  ∀ n ≥ a.m, ∀ m ≥ a.m, ε.Close (a n) (a m)

/-- Definition 6.1.3 (ε-steady, def) -/
lemma Real.steady_def (ε: ℝ) (a: Chapter6.Sequence) :
  ε.Steady a ↔ ∀ n ≥ a.m, ∀ m ≥ a.m, ε.Close (a n) (a m) := by rfl

/-- Definition 6.1.3 (Eventually ε-steady) -/
abbrev Real.EventuallySteady (ε: ℝ) (a: Chapter6.Sequence) : Prop :=
  ∃ N ≥ a.m, ε.Steady (a.from N)

/-- Definition 6.1.3 (Eventually ε-steady, def) -/
lemma Real.eventuallySteady_def (ε: ℝ) (a: Chapter6.Sequence) :
  ε.EventuallySteady a ↔ ∃ N, (N ≥ a.m) ∧ ε.Steady (a.from N) := by rfl

/-- For fixed {name}`a`, the function `ε ↦ ε.Steady s` is monotone -/
theorem Real.Steady.mono {a: Chapter6.Sequence} {ε₁ ε₂: ℝ} (hε: ε₁ ≤ ε₂) (hsteady: ε₁.Steady a) :
    ε₂.Steady a := by grind

/-- For fixed {name}`a`, the function `ε ↦ ε.EventuallySteady s` is monotone -/
theorem Real.EventuallySteady.mono {a: Chapter6.Sequence} {ε₁ ε₂: ℝ} (hε: ε₁ ≤ ε₂)
  (hsteady: ε₁.EventuallySteady a) :
    ε₂.EventuallySteady a := by peel 2 hsteady; grind [Steady.mono]

namespace Chapter6

/-- Definition 6.1.3 (Cauchy sequence) -/
abbrev Sequence.IsCauchy (a:Sequence) : Prop := ∀ ε > (0:ℝ), ε.EventuallySteady a

/-- Definition 6.1.3 (Cauchy sequence, def) -/
lemma Sequence.isCauchy_def (a:Sequence) :
  a.IsCauchy ↔ ∀ ε > (0:ℝ), ε.EventuallySteady a := by rfl

/-- This is almost the same as {name}`Chapter5.Sequence.IsCauchy.coe` -/
lemma Sequence.IsCauchy.coe (a:ℕ → ℝ) :
    (a:Sequence).IsCauchy ↔ ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, dist (a j) (a k) ≤ ε := by
  peel with ε hε
  constructor
  · rintro ⟨ N, hN, h' ⟩
    lift N to ℕ using hN; use N
    intro j hj k hk
    simp [Real.steady_def] at h'
    specialize h' j ?_ k ?_ <;> try omega
    simp_all
  rintro ⟨ N, h' ⟩; refine ⟨ max N 0, by simp, ?_ ⟩
  intro n hn m hm; simp at hn hm
  have npos : 0 ≤ n := by omega
  have mpos : 0 ≤ m := by omega
  simp [hn, hm, npos, mpos]
  lift n to ℕ using npos
  lift m to ℕ using mpos
  specialize h' n ?_ m ?_ <;> try grind

lemma Sequence.IsCauchy.mk {n₀:ℤ} (a: {n // n ≥ n₀} → ℝ) :
    (mk' n₀ a).IsCauchy
    ↔ ∀ ε > 0, ∃ N ≥ n₀, ∀ j ≥ N, ∀ k ≥ N, dist (mk' n₀ a j) (mk' n₀ a k) ≤ ε := by
  peel with ε hε
  constructor
  · rintro ⟨ N, hN, h' ⟩; refine ⟨ N, hN, ?_ ⟩
    dsimp at hN
    intro j hj k hk
    simp only [Real.Steady, show max n₀ N = N by omega] at h'
    specialize h' j ?_ k ?_ <;> try omega
    simp_all [show n₀ ≤ j by omega, show n₀ ≤ k by omega]
  rintro ⟨ N, _, _ ⟩; use max n₀ N; grind

@[coe]
abbrev Sequence.ofChapter5Sequence (a: Chapter5.Sequence) : Sequence :=
{
  m := a.n₀
  seq n := a n
  vanish n hn := by simp [a.vanish n hn]
}

instance Chapter5.Sequence.inst_coe_sequence : Coe Chapter5.Sequence Sequence where
  coe := Sequence.ofChapter5Sequence

@[simp]
theorem Chapter5.coe_sequence_eval (a: Chapter5.Sequence) (n:ℤ) : (a:Sequence) n = (a n:ℝ) := rfl

theorem Sequence.is_steady_of_rat (ε:ℚ) (a: Chapter5.Sequence) :
    ε.Steady a ↔ (ε:ℝ).Steady (a:Sequence) := by
  -- [Exercise solution]
  rw [Rat.steady_def, Real.steady_def]
  constructor <;> intro h n hn m hm
  · have hnm := h n hn m hm
    rw [Rat.Close] at hnm
    rw [Real.Close, Real.dist_eq, Chapter5.coe_sequence_eval, Chapter5.coe_sequence_eval]
    exact_mod_cast hnm
  · have hnm := h n hn m hm
    rw [Real.Close, Real.dist_eq, Chapter5.coe_sequence_eval, Chapter5.coe_sequence_eval] at hnm
    rw [Rat.Close]
    exact_mod_cast hnm

theorem Sequence.is_eventuallySteady_of_rat (ε:ℚ) (a: Chapter5.Sequence) :
    ε.EventuallySteady a ↔ (ε:ℝ).EventuallySteady (a:Sequence) := by
  -- [Exercise solution]
  have hfrom : ∀ N : ℤ, ((a.from N : Chapter5.Sequence) : Sequence) = (a : Sequence).from N := by
    intro N
    apply Sequence.ext (by rfl)
    ext n
    by_cases hn : n ≥ max a.n₀ N
    · have hn1 : n ≥ N := le_trans (le_max_right _ _) hn
      have hn2 : n ≥ a.n₀ := le_trans (le_max_left _ _) hn
      rw [Chapter5.coe_sequence_eval, Chapter5.Sequence.from_eval a hn1,
        Sequence.from_eval (a : Sequence) hn1, Chapter5.coe_sequence_eval]
    · have h1 : ((a.from N : Chapter5.Sequence) : Sequence) n = 0 :=
        ((a.from N : Chapter5.Sequence) : Sequence).vanish n (by simp; omega)
      have h2 : ((a : Sequence).from N) n = 0 :=
        ((a : Sequence).from N).vanish n (by simp; omega)
      rw [h1, h2]
  rw [Rat.eventuallySteady_def, Real.eventuallySteady_def]
  simp_rw [is_steady_of_rat, hfrom]

/-- Proposition 6.1.4 -/
theorem Sequence.isCauchy_of_rat (a: Chapter5.Sequence) : a.IsCauchy ↔ (a:Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  constructor
  swap
  . intro h; rw [isCauchy_def] at h
    rw [Chapter5.Sequence.isCauchy_def]
    intro ε hε
    specialize h ε (by positivity)
    rwa [is_eventuallySteady_of_rat]
  intro h
  rw [Chapter5.Sequence.isCauchy_def] at h
  rw [isCauchy_def]
  intro ε hε
  obtain ⟨ε', hε', hlt⟩ := exists_pos_rat_lt hε
  specialize h ε' hε'
  rw [is_eventuallySteady_of_rat] at h
  exact h.mono (le_of_lt hlt)

end Chapter6

/-- Definition 6.1.5 (CloseSeq) -/
abbrev Real.CloseSeq (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) : Prop := ∀ n ≥ a.m, ε.Close (a n) L

/-- Definition 6.1.5 (CloseSeq, def) -/
theorem Real.closeSeq_def (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) :
  ε.CloseSeq a L ↔ ∀ n ≥ a.m, dist (a n) L ≤ ε := by rfl

/-- Definition 6.1.5 (EventuallyClose) -/
abbrev Real.EventuallyClose (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) : Prop :=
  ∃ N ≥ a.m, ε.CloseSeq (a.from N) L

/-- Definition 6.1.5 (EventuallyClose, def) -/
theorem Real.eventuallyClose_def (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) :
  ε.EventuallyClose a L ↔ ∃ N, (N ≥ a.m) ∧ ε.CloseSeq (a.from N) L := by rfl

theorem Real.CloseSeq.coe (ε : ℝ) (a : ℕ → ℝ) (L : ℝ):
  (ε.CloseSeq a L) ↔ ∀ n, dist (a n) L ≤ ε := by
  constructor
  . intro h n; specialize h n; grind
  . intro h n hn; lift n to ℕ using (by omega); specialize h n; grind

theorem Real.CloseSeq.mono {a: Chapter6.Sequence} {ε₁ ε₂ L: ℝ} (hε: ε₁ ≤ ε₂)
  (hclose: ε₁.CloseSeq a L) :
    ε₂.CloseSeq a L := by peel 2 hclose; rw [Real.Close, Real.dist_eq] at *; linarith

theorem Real.EventuallyClose.mono {a: Chapter6.Sequence} {ε₁ ε₂ L: ℝ} (hε: ε₁ ≤ ε₂)
  (hclose: ε₁.EventuallyClose a L) :
    ε₂.EventuallyClose a L := by peel 2 hclose; grind [CloseSeq.mono]
namespace Chapter6

abbrev Sequence.TendsTo (a:Sequence) (L:ℝ) : Prop :=
  ∀ ε > (0:ℝ), ε.EventuallyClose a L

theorem Sequence.tendsTo_def (a:Sequence) (L:ℝ) :
  a.TendsTo L ↔ ∀ ε > (0:ℝ), ε.EventuallyClose a L := by rfl

/-- Exercise 6.1.2 -/
theorem Sequence.tendsTo_iff (a:Sequence) (L:ℝ) :
  a.TendsTo L ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| ≤ ε := by
  -- [Exercise solution]
  rw [tendsTo_def]
  constructor <;> intro h ε hε
  · obtain ⟨N, hN, hclose⟩ := h ε hε
    use N
    intro n hn
    have hle : n ≥ (a.from N).m := by simp; omega
    have hcn := hclose n hle
    rw [Real.Close, Real.dist_eq, Sequence.from_eval a hn] at hcn
    exact hcn
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max N a.m, le_max_right _ _, ?_⟩
    intro n hn
    dsimp only [Sequence.from] at hn
    have hn_N : n ≥ N := by omega
    have hn_max : n ≥ max N a.m := by omega
    rw [Real.Close, Real.dist_eq, Sequence.from_eval a hn_max]
    exact hN n hn_N

noncomputable def seq_6_1_6 : Sequence := (fun (n:ℕ) ↦ 1-(10:ℝ)^(-(n:ℤ)-1):Sequence)

/-- Examples 6.1.6 (0.1 close) -/
example : (0.1:ℝ).CloseSeq seq_6_1_6 1 := by
  rw [seq_6_1_6, Real.CloseSeq.coe]
  intro n
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg]
    rw (occs := .pos [2]) [show (1:ℝ) = 1 - 0 by norm_num]
    gcongr
    positivity
  ), sub_sub_cancel, show (0.1:ℝ) = (10:ℝ)^(-1:ℤ) by norm_num]
  gcongr <;> grind


/-- Examples 6.1.6 (0.01 not close) -/
example : ¬ (0.01:ℝ).CloseSeq seq_6_1_6 1 := by
  intro h; specialize h 0 (by positivity); simp [seq_6_1_6] at h; norm_num at h

/-- Examples 6.1.6 (0.01 eventually close) -/
example : (0.01:ℝ).EventuallyClose seq_6_1_6 1 := by
  -- [Exercise solution]
  refine ⟨1, by simp [seq_6_1_6], ?_⟩
  intro n hn
  simp [seq_6_1_6] at hn
  have hnpos : 0 ≤ n := by omega
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ hn]
  lift n to ℕ using hnpos
  simp only [seq_6_1_6, Sequence.eval_coe]
  rw [show (1 - (10:ℝ)^(-(n:ℤ)-1)) - 1 = -((10:ℝ)^(-(n:ℤ)-1)) by ring, abs_neg,
    abs_of_nonneg (by positivity), show (0.01:ℝ) = (10:ℝ)^(-2:ℤ) by norm_num]
  gcongr
  · norm_num
  · omega

/-- Examples 6.1.6 (tends to 1) -/
example : seq_6_1_6.TendsTo 1 := by
  -- [Exercise solution]
  rw [Sequence.tendsTo_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  use (N : ℤ)
  intro n hn
  have hnpos : 0 ≤ n := by omega
  lift n to ℕ using hnpos
  simp only [seq_6_1_6, Sequence.eval_coe]
  rw [show (1 - (10:ℝ)^(-(n:ℤ)-1)) - 1 = -((10:ℝ)^(-(n:ℤ)-1)) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hpow_ge : (N : ℝ) ≤ (10 : ℝ) ^ (n + 1) := by
    have h1 : N ≤ n + 1 := by omega
    have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ (n + 1) ≤ (10 : ℝ) ^ (n + 1) := by gcongr; norm_num
    calc (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast h1
    _ ≤ (2 ^ (n + 1) : ℕ) := by exact_mod_cast le_of_lt h2
    _ = (2 : ℝ) ^ (n + 1) := by push_cast; rfl
    _ ≤ (10 : ℝ) ^ (n + 1) := h3
  calc (10 : ℝ) ^ (-(n : ℤ) - 1)
    _ = ((10 : ℝ) ^ (n + 1))⁻¹ := by
        rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    _ ≤ (N : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hNpos]
        exact hpow_ge
    _ ≤ ε := by
        rw [inv_le_comm₀ hNpos hε]
        rw [one_div] at hN
        exact le_of_lt hN

/-- Proposition 6.1.7 (Uniqueness of limits) -/
theorem Sequence.tendsTo_unique (a:Sequence) {L L':ℝ} (h:L ≠ L') :
    ¬ (a.TendsTo L ∧ a.TendsTo L') := by
  -- This proof is written to follow the structure of the original text.
  by_contra this
  obtain ⟨hL, hL'⟩ := this
  replace h : L - L' ≠ 0 := by grind
  replace h : |L-L'| > 0 := by positivity
  set ε := |L-L'| / 3
  have hε : ε > 0 := by positivity
  rw [tendsTo_iff] at hL hL'
  specialize hL ε hε; obtain ⟨N, hN⟩ := hL
  specialize hL' ε hε; obtain ⟨M, hM⟩ := hL'
  set n := max N M
  specialize hN n (by omega)
  specialize hM n (by omega)
  have : |L-L'| ≤ 2 * |L-L'|/3 := calc
    _ = dist L L' := by rw [Real.dist_eq]
    _ ≤ dist L (a.seq n) + dist (a.seq n) L' := dist_triangle _ _ _
    _ ≤ ε + ε := by rw [←Real.dist_eq] at hN hM; rw [dist_comm] at hN; gcongr
    _ = 2 * |L-L'|/3 := by grind
  linarith

/-- Definition 6.1.8 (Convergent) -/
abbrev Sequence.Convergent (a:Sequence) : Prop := ∃ L, a.TendsTo L

/-- Definition 6.1.8 (Convergent, def) -/
theorem Sequence.convergent_def (a:Sequence) : a.Convergent ↔ ∃ L, a.TendsTo L := by rfl

/-- Definition 6.1.8 (Divergent) -/
abbrev Sequence.Divergent (a:Sequence) : Prop := ¬ a.Convergent

/-- Definition 6.1.8 (Divergent, def) -/
theorem Sequence.divergent_def (a:Sequence) : a.Divergent ↔ ¬ a.Convergent := by rfl

open Classical in
/--
  Definition 6.1.8.  We give the limit of a sequence the junk value of {lean}`0` if it is not convergent.
-/
noncomputable abbrev lim (a:Sequence) : ℝ := if h: a.Convergent then h.choose else 0

/-- Definition 6.1.8 (lim, def) -/
theorem Sequence.lim_def {a:Sequence} (h: a.Convergent) : a.TendsTo (lim a) := by
  simp [lim, h]; exact h.choose_spec

/-- Definition 6.1.8 (lim, characterization) -/
theorem Sequence.lim_eq {a:Sequence} {L:ℝ} :
a.TendsTo L ↔ a.Convergent ∧ lim a = L := by
  constructor
  . intro h; by_contra! eq
    have : a.Convergent := by rw [convergent_def]; use L
    replace eq := a.tendsTo_unique (eq this)
    apply lim_def at this; tauto
  intro ⟨ h, rfl ⟩; convert lim_def h


/-- Proposition 6.1.11 -/
theorem Sequence.lim_harmonic :
    ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).Convergent ∧ lim ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence) = 0 := by
  -- This proof is written to follow the structure of the original text.
  rw [←lim_eq, tendsTo_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_int_gt (1 / ε); use N; intro n hn
  have hNpos : (N:ℝ) > 0 := by apply LT.lt.trans _ hN; positivity
  simp at hNpos
  have hnpos : n ≥ 0 := by linarith
  simp [hnpos, abs_inv]
  calc
    _ ≤ (N:ℝ)⁻¹ := by
      rw [inv_le_inv₀] <;> try positivity
      calc
        _ ≤ (n:ℝ) := by simp [hn]
        _ = (n.toNat:ℤ) := by simp [hnpos]
        _ = n.toNat := rfl
        _ ≤ (n.toNat:ℝ) + 1 := by linarith
        _ ≤ _ := le_abs_self _
    _ ≤ ε := by
      rw [inv_le_comm₀] <;> try positivity
      rw [←inv_eq_one_div _] at hN; order

/-- Proposition 6.1.12 / Exercise 6.1.5 -/
theorem Sequence.IsCauchy.convergent {a:Sequence} (h:a.Convergent) : a.IsCauchy := by
  -- [Exercise solution]
  obtain ⟨L, hL⟩ := h
  rw [tendsTo_iff] at hL
  rw [isCauchy_def]
  intro ε hε
  obtain ⟨N, hN⟩ := hL (ε / 2) (half_pos hε)
  refine ⟨max N a.m, le_max_right _ _, ?_⟩
  intro j hj k hk
  have hj_max : j ≥ max N a.m := by simp at hj; omega
  have hk_max : k ≥ max N a.m := by simp at hk; omega
  have hj_N : j ≥ N := by simp at hj; omega
  have hk_N : k ≥ N := by simp at hk; omega
  rw [Real.Close, Real.dist_eq, Sequence.from_eval a hj_max, Sequence.from_eval a hk_max]
  have h1 := hN j hj_N
  have h2 := hN k hk_N
  calc |a j - a k|
    _ = |(a j - L) - (a k - L)| := by ring_nf
    _ ≤ |a j - L| + |a k - L| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Example 6.1.13 (not eventually steady) -/
example : ¬ (0.1:ℝ).EventuallySteady ((fun n ↦ (-1:ℝ)^n):Sequence) := by
  -- [Exercise solution]
  rintro ⟨N, hN, hsteady⟩
  lift N to ℕ using hN
  have hclose := hsteady N (by simp) (N + 1) (by simp)
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ (by simp), Sequence.from_eval _ (by simp)] at hclose
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; rfl] at hclose
  have hdiff : (-1 : ℝ) ^ N - (-1 : ℝ) ^ (N + 1) = 2 * (-1 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hclose
  norm_num at hclose

/-- Example 6.1.13 (not Cauchy) -/
example : ¬ ((fun n ↦ (-1:ℝ)^n):Sequence).IsCauchy := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hN, hsteady⟩ := h 0.1 (by norm_num)
  lift N to ℕ using hN
  have hclose := hsteady N (by simp) (N + 1) (by simp)
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ (by simp), Sequence.from_eval _ (by simp)] at hclose
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; rfl] at hclose
  have hdiff : (-1 : ℝ) ^ N - (-1 : ℝ) ^ (N + 1) = 2 * (-1 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hclose
  norm_num at hclose

/-- Example 6.1.13 (not convergent) -/
example : ¬ ((fun n ↦ (-1:ℝ)^n):Sequence).Convergent := by
  -- [Exercise solution]
  intro h
  have hcauchy := Sequence.IsCauchy.convergent h
  obtain ⟨N, hN, hsteady⟩ := hcauchy 0.1 (by norm_num)
  lift N to ℕ using hN
  have hclose := hsteady N (by simp) (N + 1) (by simp)
  rw [Real.Close, Real.dist_eq, Sequence.from_eval _ (by simp), Sequence.from_eval _ (by simp)] at hclose
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; rfl] at hclose
  have hdiff : (-1 : ℝ) ^ N - (-1 : ℝ) ^ (N + 1) = 2 * (-1 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hclose
  norm_num at hclose

/-- Proposition 6.1.15 / Exercise 6.1.6 (Formal limits are genuine limits) -/
theorem Sequence.lim_eq_LIM {a:ℕ → ℚ} (h: (a:Chapter5.Sequence).IsCauchy) :
    ((a:Chapter5.Sequence):Sequence).TendsTo (Chapter5.Real.equivR (Chapter5.LIM a)) := by
  -- [Exercise solution]
  rw [tendsTo_iff]
  intro ε hε
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt hε
  obtain ⟨N, hN⟩ := Chapter5.Sequence.difference_approaches_zero h q hq_pos
  use (N : ℤ)
  intro n hn
  have hnpos : 0 ≤ n := by omega
  lift n to ℕ using hnpos
  have hn_nat : n ≥ N := by omega
  have hdiff := hN n hn_nat
  rw [Chapter5.Real.dist_le_iff] at hdiff
  obtain ⟨hlo, hhi⟩ := hdiff
  have hloR : (a n : ℝ) - (q : ℝ) ≤ Chapter5.Real.equivR (Chapter5.LIM a) := by
    have h1 := (map_le_map_iff Chapter5.Real.equivR_ordered_ring).mpr hlo
    rw [map_sub] at h1
    change Chapter5.Real.equivR (a n : Chapter5.Real) - Chapter5.Real.equivR (q : Chapter5.Real) ≤
      Chapter5.Real.equivR (Chapter5.LIM a) at h1
    rw [Chapter5.Real.equivR_ratCast, Chapter5.Real.equivR_ratCast] at h1
    exact h1
  have hhiR : Chapter5.Real.equivR (Chapter5.LIM a) ≤ (a n : ℝ) + (q : ℝ) := by
    have h2 := (map_le_map_iff Chapter5.Real.equivR_ordered_ring).mpr hhi
    rw [map_add] at h2
    change Chapter5.Real.equivR (Chapter5.LIM a) ≤
      Chapter5.Real.equivR (a n : Chapter5.Real) + Chapter5.Real.equivR (q : Chapter5.Real) at h2
    rw [Chapter5.Real.equivR_ratCast, Chapter5.Real.equivR_ratCast] at h2
    exact h2
  have heval : ((a : Chapter5.Sequence) : Sequence) (n : ℤ) = (a n : ℝ) := by
    rw [Chapter5.coe_sequence_eval, Chapter5.Sequence.eval_coe]
  rw [heval]
  rw [abs_le]
  constructor <;> linarith

/-- Definition 6.1.16 (BoundedBy) -/
abbrev Sequence.BoundedBy (a:Sequence) (M:ℝ) : Prop :=
  ∀ n, |a n| ≤ M

/-- Definition 6.1.16 (BoundedBy, def) -/
lemma Sequence.boundedBy_def (a:Sequence) (M:ℝ) :
  a.BoundedBy M ↔ ∀ n, |a n| ≤ M := by rfl

/-- Definition 6.1.16 (IsBounded) -/
abbrev Sequence.IsBounded (a:Sequence) : Prop := ∃ M ≥ 0, a.BoundedBy M

/-- Definition 6.1.16 (IsBounded, def) -/
lemma Sequence.isBounded_def (a:Sequence) :
  a.IsBounded ↔ ∃ M ≥ 0, a.BoundedBy M := by rfl

theorem Sequence.bounded_of_cauchy {a:Sequence} (h: a.IsCauchy) : a.IsBounded := by
  -- [Exercise solution]
  obtain ⟨N, hN0, hN⟩ := h 1 (by norm_num)
  have htail : ∀ n ≥ N, |a n| ≤ 1 + |a N| := by
    intro n hn
    have hclose := hN n (by simp; omega) N (by simp; omega)
    rw [Real.Close, Real.dist_eq, Sequence.from_eval a hn, Sequence.from_eval a (le_refl N)] at hclose
    calc |a n| = |(a n - a N) + a N| := by ring_nf
    _ ≤ |a n - a N| + |a N| := abs_add_le _ _
    _ ≤ 1 + |a N| := by linarith
  have hfin : ∀ (k : ℕ) (f : Fin k → ℝ), ∃ M ≥ 0, ∀ i, |f i| ≤ M := by
    intro k
    induction k with
    | zero =>
      intro f
      exact ⟨0, le_refl 0, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro f
      obtain ⟨M, hM0, hM⟩ := ih (fun i : Fin k ↦ f i.castSucc)
      refine ⟨M + |f (Fin.last k)|, by positivity, fun i ↦ ?_⟩
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · exact (hM j).trans (by linarith [abs_nonneg (f (Fin.last k))])
      · linarith
  let k : ℕ := (N - a.m).toNat
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := hfin k (fun i ↦ a (a.m + i))
  refine ⟨max M₀ (1 + |a N|), by positivity, ?_⟩
  intro n
  by_cases hn_lo : n < a.m
  · rw [a.vanish n hn_lo, abs_zero]
    exact le_trans hM₀_nonneg (le_max_left _ _)
  · by_cases hn_hi : n < N
    · have hk : (n - a.m).toNat < k := by omega
      have hi := hM₀ ⟨(n - a.m).toNat, hk⟩
      have hidx : a.m + ((n - a.m).toNat : ℤ) = n := by omega
      dsimp at hi
      rw [hidx] at hi
      exact le_trans hi (le_max_left _ _)
    · exact le_trans (htail n (by omega)) (le_max_right _ _)

/-- Corollary 6.1.17 -/
theorem Sequence.bounded_of_convergent {a:Sequence} (h: a.Convergent) : a.IsBounded := by
  -- [Exercise solution]
  exact bounded_of_cauchy (IsCauchy.convergent h)

/-- Example 6.1.18 (not bounded) -/
example : ¬ ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).IsBounded := by
  -- [Exercise solution]
  by_contra h
  obtain ⟨M, _, hM⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hbound := hM (N : ℤ)
  simp at hbound
  rw [abs_of_nonneg (by positivity)] at hbound
  linarith

/-- Example 6.1.18 (not convergent) -/
example : ¬ ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).Convergent := by
  -- [Exercise solution]
  intro h
  have hbdd := Sequence.bounded_of_convergent h
  obtain ⟨M, _, hM⟩ := hbdd
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hbound := hM (N : ℤ)
  simp at hbound
  rw [abs_of_nonneg (by positivity)] at hbound
  linarith

instance Sequence.inst_add : Add Sequence where
  add a b := {
    m := min a.m b.m
    seq n := a n + b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.add_eval {a b: Sequence} (n:ℤ) : (a + b) n = a n + b n := rfl

theorem Sequence.add_coe (a b: ℕ → ℝ) : (a:Sequence) + (b:Sequence) = (fun n ↦ a n + b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(a) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_add {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) :
  (a+b).TendsTo (L+M) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (half_pos hε)
  use max Na Nb
  intro n hn
  have ha_n := hNa n (le_trans (le_max_left _ _) hn)
  have hb_n := hNb n (le_trans (le_max_right _ _) hn)
  simp only [add_eval]
  calc |a n + b n - (L + M)|
    _ = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ha_n hb_n
    _ = ε := add_halves ε

theorem Sequence.lim_add {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
  (a + b).Convergent ∧ lim (a + b) = lim a + lim b := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_add (lim_def ha) (lim_def hb)

instance Sequence.inst_mul : Mul Sequence where
  mul a b := {
    m := min a.m b.m
    seq n := a n * b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.mul_eval {a b: Sequence} (n:ℤ) : (a * b) n = a n * b n := rfl

theorem Sequence.mul_coe (a b: ℕ → ℝ) : (a:Sequence) * (b:Sequence) = (fun n ↦ a n * b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(b) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_mul {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) :
    (a * b).TendsTo (L * M) := by
  -- [Exercise solution]
  obtain ⟨B, hB0, hB⟩ := bounded_of_convergent ⟨M, hb⟩
  set K : ℝ := max B |L| + 1
  have hK : K > 0 := by positivity
  rw [tendsTo_iff] at ha hb ⊢
  intro ε hε
  set δ : ℝ := ε / (2 * K)
  have hδ : δ > 0 := by positivity
  obtain ⟨Na, hNa⟩ := ha δ hδ
  obtain ⟨Nb, hNb⟩ := hb δ hδ
  use max Na Nb
  intro n hn
  have ha_n := hNa n (le_trans (le_max_left _ _) hn)
  have hb_n := hNb n (le_trans (le_max_right _ _) hn)
  have hb_bd : |b n| ≤ K := le_trans (hB n) (by linarith [le_max_left B |L|])
  have hL_bd : |L| ≤ K := by linarith [le_max_right B |L|]
  simp only [mul_eval]
  calc |a n * b n - L * M|
    _ = |(a n - L) * b n + L * (b n - M)| := by ring_nf
    _ ≤ |(a n - L) * b n| + |L * (b n - M)| := abs_add_le _ _
    _ = |a n - L| * |b n| + |L| * |b n - M| := by rw [abs_mul, abs_mul]
    _ ≤ δ * K + K * δ := by
        apply add_le_add
        · exact mul_le_mul ha_n hb_bd (abs_nonneg _) (by positivity)
        · exact mul_le_mul hL_bd hb_n (abs_nonneg _) (by positivity)
    _ = ε := by dsimp [δ]; field_simp [hK.ne']; ring

theorem Sequence.lim_mul {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (a * b).Convergent ∧ lim (a * b) = lim a * lim b := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_mul (lim_def ha) (lim_def hb)


instance Sequence.inst_smul : SMul ℝ Sequence where
  smul c a := {
    m := a.m
    seq n := c * a n
    vanish n hn := by simp [a.vanish n hn]
  }

@[simp]
theorem Sequence.smul_eval {a: Sequence} (c: ℝ) (n:ℤ) : (c • a) n = c * a n := rfl

theorem Sequence.smul_coe (c:ℝ) (a:ℕ → ℝ) : (c • (a:Sequence)) = (fun n ↦ c * a n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h, HSMul.hSMul, SMul.smul]

/-- Theorem 6.1.19(c) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_smul (c:ℝ) {a:Sequence} {L:ℝ} (ha: a.TendsTo L) :
    (c • a).TendsTo (c * L) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha ⊢
  intro ε hε
  set K : ℝ := |c| + 1
  have hK : K > 0 := by positivity
  obtain ⟨N, hN⟩ := ha (ε / K) (by positivity)
  use N
  intro n hn
  have ha_n := hN n hn
  simp only [smul_eval]
  calc |c * a n - c * L|
    _ = |c * (a n - L)| := by ring_nf
    _ = |c| * |a n - L| := abs_mul _ _
    _ ≤ K * (ε / K) := by
        apply mul_le_mul (by linarith) ha_n (abs_nonneg _) (by positivity)
    _ = ε := by field_simp [hK.ne']

theorem Sequence.lim_smul (c:ℝ) {a:Sequence} (ha: a.Convergent) :
    (c • a).Convergent ∧ lim (c • a) = c * lim a := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_smul c (lim_def ha)

instance Sequence.inst_sub : Sub Sequence where
  sub a b := {
    m := min a.m b.m
    seq n := a n - b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.sub_eval {a b: Sequence} (n:ℤ) : (a - b) n = a n - b n := rfl

theorem Sequence.sub_coe (a b: ℕ → ℝ) : (a:Sequence) - (b:Sequence) = (fun n ↦ a n - b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(d) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_sub {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) :
    (a - b).TendsTo (L - M) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (half_pos hε)
  use max Na Nb
  intro n hn
  have ha_n := hNa n (le_trans (le_max_left _ _) hn)
  have hb_n := hNb n (le_trans (le_max_right _ _) hn)
  simp only [sub_eval]
  calc |a n - b n - (L - M)|
    _ = |(a n - L) - (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ha_n hb_n
    _ = ε := add_halves ε

theorem Sequence.LIM_sub {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (a - b).Convergent ∧ lim (a - b) = lim a - lim b := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_sub (lim_def ha) (lim_def hb)

noncomputable instance Sequence.inst_inv : Inv Sequence where
  inv a := {
    m := a.m
    seq n := (a n)⁻¹
    vanish n hn := by simp [a.vanish n hn]
  }

@[simp]
theorem Sequence.inv_eval {a: Sequence} (n:ℤ) : (a⁻¹) n = (a n)⁻¹ := rfl

theorem Sequence.inv_coe (a: ℕ → ℝ) : (a:Sequence)⁻¹ = (fun n ↦ (a n)⁻¹) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(e) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_inv {a:Sequence} {L:ℝ} (ha: a.TendsTo L) (hnon: L ≠ 0) :
    (a⁻¹).TendsTo (L⁻¹) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha ⊢
  have hL_pos : |L| > 0 := abs_pos.mpr hnon
  obtain ⟨N₁, hN₁⟩ := ha (|L| / 2) (half_pos hL_pos)
  intro ε hε
  set δ : ℝ := ε * (|L| * (|L| / 2))
  have hδ : δ > 0 := by positivity
  obtain ⟨N₂, hN₂⟩ := ha δ hδ
  use max N₁ N₂
  intro n hn
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have han_ge : |L| / 2 ≤ |a n| := by
    have htri : |L| ≤ |L - a n| + |a n| := by
      calc |L| = |(L - a n) + a n| := by ring_nf
      _ ≤ |L - a n| + |a n| := abs_add_le _ _
    rw [abs_sub_comm] at htri
    linarith
  have han_ne : a n ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at han_ge
    linarith
  simp only [inv_eval]
  calc |(a n)⁻¹ - L⁻¹|
    _ = |(L - a n) / (a n * L)| := by
        congr 1
        field_simp [han_ne, hnon]
    _ = |a n - L| / (|a n| * |L|) := by
        rw [abs_div, abs_mul, abs_sub_comm L (a n)]
    _ ≤ δ / ((|L| / 2) * |L|) := by
        apply div_le_div₀ (by positivity) h2 (by positivity)
        exact mul_le_mul_of_nonneg_right han_ge (by positivity)
    _ = ε := by
        dsimp [δ]
        field_simp [hL_pos.ne']

theorem Sequence.lim_inv {a:Sequence} (ha: a.Convergent) (hnon: lim a ≠ 0) :
  (a⁻¹).Convergent ∧ lim (a⁻¹) = (lim a)⁻¹ := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_inv (lim_def ha) hnon

noncomputable instance Sequence.inst_div : Div Sequence where
  div a b := {
    m := min a.m b.m
    seq n := a n / b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.div_eval {a b: Sequence} (n:ℤ) : (a / b) n = a n / b n := rfl

theorem Sequence.div_coe (a b: ℕ → ℝ) : (a:Sequence) / (b:Sequence) = (fun n ↦ a n / b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(f) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_div {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) (hnon: M ≠ 0) :
    (a / b).TendsTo (L / M) := by
  -- [Exercise solution]
  have hmul := tendsTo_mul ha (tendsTo_inv hb hnon)
  rw [tendsTo_iff] at hmul ⊢
  simpa [div_eq_mul_inv] using hmul

theorem Sequence.lim_div {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) (hnon: lim b ≠ 0) :
  (a / b).Convergent ∧ lim (a / b) = lim a / lim b := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_div (lim_def ha) (lim_def hb) hnon

instance Sequence.inst_max : Max Sequence where
  max a b := {
    m := min a.m b.m
    seq n := max (a n) (b n)
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.max_eval {a b: Sequence} (n:ℤ) : (a ⊔ b) n = (a n) ⊔ (b n) := rfl

theorem Sequence.max_coe (a b: ℕ → ℝ) : (a:Sequence) ⊔ (b:Sequence) = (fun n ↦ max (a n) (b n)) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(g) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_max {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) :
    (max a b).TendsTo (max L M) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha ε hε
  obtain ⟨Nb, hNb⟩ := hb ε hε
  use max Na Nb
  intro n hn
  have ha_n := abs_le.mp (hNa n (le_trans (le_max_left _ _) hn))
  have hb_n := abs_le.mp (hNb n (le_trans (le_max_right _ _) hn))
  simp only [max_eval]
  rw [abs_le]
  constructor
  · have hL : L ≤ max (a n) (b n) + ε := by linarith [ha_n.1, le_max_left (a n) (b n)]
    have hM : M ≤ max (a n) (b n) + ε := by linarith [hb_n.1, le_max_right (a n) (b n)]
    linarith [max_le hL hM]
  · have han : a n ≤ max L M + ε := by linarith [ha_n.2, le_max_left L M]
    have hbn : b n ≤ max L M + ε := by linarith [hb_n.2, le_max_right L M]
    linarith [max_le han hbn]

theorem Sequence.lim_max {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (max a b).Convergent ∧ lim (max a b) = max (lim a) (lim b) := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_max (lim_def ha) (lim_def hb)

instance Sequence.inst_min : Min Sequence where
  min a b := {
    m := min a.m b.m
    seq n := min (a n) (b n)
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.min_eval {a b: Sequence} (n:ℤ) : (a ⊓ b) n = (a n) ⊓ (b n) := rfl

theorem Sequence.min_coe (a b: ℕ → ℝ) : (a:Sequence) ⊓ (b:Sequence) = (fun n ↦ min (a n) (b n)) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(h) (limit laws) -/
theorem Sequence.tendsTo_min {a b:Sequence} {L M:ℝ} (ha: a.TendsTo L) (hb: b.TendsTo M) :
    (min a b).TendsTo (min L M) := by
  -- [Exercise solution]
  rw [tendsTo_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha ε hε
  obtain ⟨Nb, hNb⟩ := hb ε hε
  use max Na Nb
  intro n hn
  have ha_n := abs_le.mp (hNa n (le_trans (le_max_left _ _) hn))
  have hb_n := abs_le.mp (hNb n (le_trans (le_max_right _ _) hn))
  simp only [min_eval]
  rw [abs_le]
  constructor
  · have han : min L M - ε ≤ a n :=
      le_trans (sub_le_sub_right (min_le_left L M) ε) (by linarith [ha_n.1])
    have hbn : min L M - ε ≤ b n :=
      le_trans (sub_le_sub_right (min_le_right L M) ε) (by linarith [hb_n.1])
    linarith [le_min han hbn]
  · have hL : min (a n) (b n) - ε ≤ L :=
      le_trans (sub_le_sub_right (min_le_left (a n) (b n)) ε) (by linarith [ha_n.2])
    have hM : min (a n) (b n) - ε ≤ M :=
      le_trans (sub_le_sub_right (min_le_right (a n) (b n)) ε) (by linarith [hb_n.2])
    linarith [le_min hL hM]

theorem Sequence.lim_min {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (min a b).Convergent ∧ lim (min a b) = min (lim a) (lim b) := by
  -- [Exercise solution]
  rw [← lim_eq]
  exact tendsTo_min (lim_def ha) (lim_def hb)

/-- Exercise 6.1.1 -/
theorem Sequence.mono_if {a: ℕ → ℝ} (ha: ∀ n, a (n+1) > a n) {n m:ℕ} (hnm: m > n) : a m > a n := by
  -- [Exercise solution]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hnm) with rfl | hlt
    · exact ha n
    · exact lt_trans (ih hlt) (ha m)

/-- Exercise 6.1.3 -/
theorem Sequence.tendsTo_of_from {a: Sequence} {c:ℝ} (m:ℤ) :
    a.TendsTo c ↔ (a.from m).TendsTo c := by
  -- [Exercise solution]
  rw [tendsTo_iff, tendsTo_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    use max N m
    intro n hn
    rw [Sequence.from_eval a (le_trans (le_max_right _ _) hn)]
    exact hN n (le_trans (le_max_left _ _) hn)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    use max N m
    intro n hn
    rw [← Sequence.from_eval a (le_trans (le_max_right _ _) hn)]
    exact hN n (le_trans (le_max_left _ _) hn)

/-- Exercise 6.1.4 -/
theorem Sequence.tendsTo_of_shift {a: Sequence} {c:ℝ} (k:ℕ) :
    a.TendsTo c ↔ (Sequence.mk' a.m (fun n : {n // n ≥ a.m} ↦ a (n+k))).TendsTo c := by
  -- [Exercise solution]
  set b : Sequence := Sequence.mk' a.m (fun n : {n // n ≥ a.m} ↦ a (n + k))
  rw [tendsTo_iff, tendsTo_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    use max N a.m
    intro n hn
    have hnm : n ≥ a.m := le_trans (le_max_right _ _) hn
    have hnk : n + (k : ℤ) ≥ N := by
      have : n ≥ N := le_trans (le_max_left _ _) hn
      omega
    have hbn : b n = a (n + k) := Sequence.eval_mk _ hnm
    rw [hbn]
    exact hN (n + k) hnk
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    use max N a.m + k
    intro n hn
    set n' : ℤ := n - k
    have hn'm : n' ≥ a.m := by dsimp [n']; omega
    have hn'N : n' ≥ N := by dsimp [n']; omega
    have hbn' : b n' = a (n' + k) := Sequence.eval_mk _ hn'm
    have hnk : n' + (k : ℤ) = n := by dsimp [n']; omega
    rw [hnk] at hbn'
    rw [← hbn']
    exact hN n' hn'N

/-- Exercise 6.1.7 -/
theorem Sequence.isBounded_of_rat (a: Chapter5.Sequence) :
    a.IsBounded ↔ (a:Sequence).IsBounded := by
  -- [Exercise solution]
  rw [Chapter5.Sequence.isBounded_def, Sequence.isBounded_def]
  constructor
  · rintro ⟨M, hM0, hM⟩
    refine ⟨(M : ℝ), by exact_mod_cast hM0, ?_⟩
    intro n
    rw [Chapter5.coe_sequence_eval]
    exact_mod_cast hM n
  · rintro ⟨M, hM0, hM⟩
    obtain ⟨q, hq⟩ := exists_rat_gt M
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hM0 hq
      exact_mod_cast le_of_lt this
    refine ⟨q, hq0, ?_⟩
    intro n
    have hn := hM n
    rw [Chapter5.coe_sequence_eval] at hn
    have hn_lt : |(a n : ℝ)| < (q : ℝ) := lt_of_le_of_lt hn hq
    exact_mod_cast le_of_lt hn_lt

/-- Exercise 6.1.9 -/
theorem Sequence.lim_div_fail :
    ∃ a b, a.Convergent
    ∧ b.Convergent
    ∧ lim b = 0
    ∧ ¬ ((a / b).Convergent ∧ lim (a / b) = lim a / lim b) := by
  -- [Exercise solution]
  let a : Sequence := ((fun (_ : ℕ) ↦ (1 : ℝ)) : Sequence)
  let b : Sequence := ((fun (n : ℕ) ↦ (n + 1 : ℝ)⁻¹) : Sequence)
  refine ⟨a, b, ?_, lim_harmonic.1, lim_harmonic.2, ?_⟩
  · refine ⟨1, ?_⟩
    rw [tendsTo_iff]
    intro ε hε
    use 0
    intro n hn
    have hnpos : 0 ≤ n := hn
    lift n to ℕ using hnpos
    simp [a, hε.le]
  · rintro ⟨hconv, _⟩
    obtain ⟨M, _, hM⟩ := bounded_of_convergent hconv
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hbound := hM (N : ℤ)
    have heval : (a / b) (N : ℤ) = (N : ℝ) + 1 := by
      rw [div_eval]
      have ha_n : a (N : ℤ) = 1 := by simp [a]
      have hb_n : b (N : ℤ) = (N + 1 : ℝ)⁻¹ := by simp [b]
      rw [ha_n, hb_n, div_inv_eq_mul, one_mul]
    rw [heval, abs_of_nonneg (by positivity)] at hbound
    linarith

theorem Chapter5.Sequence.IsCauchy_iff (a:Chapter5.Sequence) :
    a.IsCauchy ↔ ∀ ε > (0:ℝ), ∃ N ≥ a.n₀, ∀ n ≥ N, ∀ m ≥ N, |a n - a m| ≤ ε := by
  -- [Exercise solution]
  rw [Sequence.isCauchy_of_rat, Sequence.isCauchy_def]
  constructor
  · intro h ε hε
    obtain ⟨N, hN0, hN⟩ := h ε hε
    change N ≥ a.n₀ at hN0
    refine ⟨N, hN0, ?_⟩
    intro n hn m hm
    have hn_max : n ≥ ((a : Sequence).from N).m := by dsimp [Sequence.from]; omega
    have hm_max : m ≥ ((a : Sequence).from N).m := by dsimp [Sequence.from]; omega
    have hclose := hN n hn_max m hm_max
    rw [Real.Close, Real.dist_eq, Sequence.from_eval (a : Sequence) hn,
      Sequence.from_eval (a : Sequence) hm, Chapter5.coe_sequence_eval,
      Chapter5.coe_sequence_eval] at hclose
    exact_mod_cast hclose
  · intro h ε hε
    obtain ⟨N, hN0, hN⟩ := h ε hε
    refine ⟨N, hN0, ?_⟩
    intro n hn m hm
    dsimp [Sequence.from] at hn hm
    have hn_N : n ≥ N := by omega
    have hm_N : m ≥ N := by omega
    rw [Real.Close, Real.dist_eq, Sequence.from_eval (a : Sequence) hn_N,
      Sequence.from_eval (a : Sequence) hm_N, Chapter5.coe_sequence_eval,
      Chapter5.coe_sequence_eval]
    exact_mod_cast hN n hn_N m hm_N
end Chapter6

-- additional definitions for exercise 6.1.10
abbrev Real.SeqCloseSeq (ε: ℝ) (a b: Chapter5.Sequence) : Prop :=
  ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n)

abbrev Real.SeqEventuallyClose (ε: ℝ) (a b: Chapter5.Sequence): Prop :=
  ∃ N, ε.SeqCloseSeq (a.from N) (b.from N)

-- extended definition of rational sequences equivalence but with positive real ε
abbrev Chapter5.Sequence.RatEquiv (a b: ℕ → ℚ) : Prop :=
  ∀ (ε:ℝ), ε > 0 → ε.SeqEventuallyClose (a:Chapter5.Sequence) (b:Chapter5.Sequence)

namespace Chapter6
/-- Exercise 6.1.10 -/
theorem Chapter5.Sequence.equiv_rat (a b: ℕ → ℚ) :
  Chapter5.Sequence.Equiv a b ↔ Chapter5.Sequence.RatEquiv a b := by
  -- [Exercise solution]
  rw [Chapter5.Sequence.equiv_iff]
  constructor
  · intro h ε hε
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt hε
    obtain ⟨N, hN⟩ := h q hq_pos
    refine ⟨(N : ℤ), ?_⟩
    intro n hn1 hn2
    dsimp [Chapter5.Sequence.from] at hn1 hn2
    have hn_N : n ≥ (N : ℤ) := by omega
    have hn_nonneg : 0 ≤ n := by omega
    lift n to ℕ using hn_nonneg
    rw [Real.Close, Real.dist_eq,
      Chapter5.Sequence.from_eval (a : Chapter5.Sequence) hn_N,
      Chapter5.Sequence.from_eval (b : Chapter5.Sequence) hn_N,
      Chapter5.Sequence.eval_coe, Chapter5.Sequence.eval_coe]
    have hq_le : |a n - b n| ≤ q := hN n (by omega)
    have hR_le : |(a n : ℝ) - (b n : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hq_le
    exact le_trans hR_le (le_of_lt hq_lt)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε : ℝ) (by exact_mod_cast hε)
    use N.toNat
    intro n hn
    have hn_N : (n : ℤ) ≥ N := by omega
    have hn1 : (n : ℤ) ≥ ((a : Chapter5.Sequence).from N).n₀ := by simp; omega
    have hn2 : (n : ℤ) ≥ ((b : Chapter5.Sequence).from N).n₀ := by simp; omega
    have hclose := hN (n : ℤ) hn1 hn2
    rw [Real.Close, Real.dist_eq,
      Chapter5.Sequence.from_eval (a : Chapter5.Sequence) hn_N,
      Chapter5.Sequence.from_eval (b : Chapter5.Sequence) hn_N,
      Chapter5.Sequence.eval_coe, Chapter5.Sequence.eval_coe] at hclose
    exact_mod_cast hclose

end Chapter6
