import Mathlib.Tactic
import Analysis.Appendix_B_1

/-!
# Analysis I, Appendix B.2: The decimal representation of real numbers

An implementation of the decimal representation of Mathlib's real numbers {lean}`ℝ`.

This is separate from the way decimal numerals are already represented in Mathlib.  We also represent the integer part of the natural numbers just by {lean}`ℕ`, avoiding using the decimal representation from the
previous section, although we still retain the {name}`AppendixB.Digit` class.
-/

namespace AppendixB

structure NNRealDecimal where
  intPart : ℕ
  fracPart : ℕ → Digit

open NNReal NNRealDecimal

#check mk

@[coe]
noncomputable def NNRealDecimal.toNNReal (d:NNRealDecimal) : NNReal :=
  d.intPart + ∑' i, (d.fracPart i) * (10:NNReal) ^ (-i-1:ℝ)

noncomputable instance NNRealDecimal.instCoeNNReal : Coe NNRealDecimal NNReal where
  coe := toNNReal

/-- Exercise B.2.1 -/
theorem NNRealDecimal.toNNReal_conv (d:NNRealDecimal) :
  Summable fun i ↦ (d.fracPart i) * (10:NNReal) ^ (-i-1:ℝ) := by
  -- [Exercise solution]
  rw [← NNReal.summable_coe]
  have hgeom : Summable (fun i : ℕ ↦ (1 / 10 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hgeom
  push_cast
  have hdig : (d.fracPart i : ℝ) ≤ 9 := by
    exact_mod_cast Nat.le_of_lt_succ (d.fracPart i).lt
  have hpow : (10 : ℝ) ^ (-(i : ℝ) - 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ i := by
    rw [show (-(i : ℝ) - 1) = (-1 : ℝ) + (-(i : ℝ)) by ring, Real.rpow_add (by norm_num)]
    rw [Real.rpow_neg_one, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp [one_div]
  rw [hpow]
  calc
    (d.fracPart i : ℝ) * ((1 / 10 : ℝ) * (1 / 10 : ℝ) ^ i)
      ≤ 9 * ((1 / 10 : ℝ) * (1 / 10 : ℝ) ^ i) := by gcongr
    _ ≤ 1 * (1 / 10 : ℝ) ^ i := by
      have hpos : 0 ≤ (1 / 10 : ℝ) ^ i := by positivity
      linarith
    _ = (1 / 10 : ℝ) ^ i := one_mul _

theorem NNRealDecimal.surj (x:NNReal) : ∃ d:NNRealDecimal, x = d := by
  -- This proof is written to follow the structure of the original text.
  by_cases h : x = 0
  . use mk 0 fun _ ↦ 0; simp [h, toNNReal]
  let s : ℕ → ℕ := fun n ↦ ⌊ x * 10^n ⌋₊
  have hs (n:ℕ) : s n ≤ x * 10^n := Nat.floor_le (by positivity)
  have hs' (n:ℕ) : x * 10^n < s n + 1 := Nat.lt_floor_add_one _
  have hdigit (n:ℕ) : ∃ a:Digit, s (n+1) = 10 * s n + (a:ℕ) := by
    have hl : (10:NNReal) * s n < s (n+1) + 1 := calc
      _ ≤ 10 * (x * 10^n) := by gcongr; grind
      _ = x * 10^(n+1) := by ring_nf
      _ < _ := hs' _
    have hu : s (n+1) < (10:NNReal) * s n + 10 := calc
      _ ≤ x * 10^(n+1) := hs (n+1)
      _ = 10 * (x * 10^n) := by ring_nf
      _ < 10 * (s n + 1) := by gcongr; grind
      _ = _ := by ring
    norm_cast at hl hu
    set d := s (n+1) - 10 * s n
    have hd : d < 10 := by omega
    have : s (n+1) = 10 * s n + d := by omega
    use Digit.mk hd
  choose a ha using hdigit
  set d := mk (s 0) a; use d
  have hsum (n:ℕ) : s n * (10:NNReal)^(-n:ℝ) = s 0 + ∑ i ∈ .range n, a i * (10:NNReal)^(-i-1:ℝ) := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [ha n]; calc
        _ = s n * (10:NNReal)^(-n:ℝ) + a n * 10^(-n-1:ℝ) := by
          simp [add_mul]; ring_nf; congr 1
          rw [mul_assoc, ←rpow_add_one]; ring_nf; norm_num
        _ = s 0 + (∑ i ∈ .range n, a i * (10:NNReal)^(-i-1:ℝ) + a n * 10^(-n-1:ℝ)) := by grind
        _ = _ := by congr; symm; apply Finset.sum_range_succ
  have := (d.toNNReal_conv.tendsto_sum_tsum_nat).const_add (s 0:NNReal)
  convert_to Filter.atTop.Tendsto (fun n ↦ s n * (10:NNReal)^(-n:ℝ)) (nhds (d:NNReal)) at this
  . ext n; rw [hsum n]
  . rfl
  apply tendsto_nhds_unique _ this
  apply Filter.Tendsto.squeeze (g := fun n:ℕ ↦ x - (10:NNReal)^(-n:ℝ)) (h := fun _ ↦ x)
  . convert Filter.Tendsto.const_sub (c := 0) x _
    . simp
    convert tendsto_pow_atTop_nhds_zero_of_lt_one (?_:(1/10:NNReal) < 1) with n
    . rw [←rpow_natCast, one_div, inv_rpow, rpow_neg]
    apply div_lt_one_of_lt; norm_num
  . exact tendsto_const_nhds
  . intro n; simp; calc
    _ = (x * 10^n) * (10:NNReal)^(-n:ℝ) := by
      rw [mul_assoc, ←rpow_natCast, ←rpow_add]; simp; norm_num
    _ ≤ ((s n:NNReal) + 1)*(10:NNReal)^(-n:ℝ) := by gcongr; grind [le_of_lt]
    _ = _ := by ring
  intro n; simp; calc
    _ ≤ (x * 10^n) * (10:NNReal)^(-n:ℝ) := by gcongr; grind
    _ = x := by rw [mul_assoc, ←rpow_natCast, ←rpow_add]; simp; norm_num

/-- Proposition B.2.2 -/
theorem NNRealDecimal.not_inj : (1:NNReal) = (mk 1 fun _ ↦ 0) ∧ (1:NNReal) = (mk 0 fun _ ↦ 9) := by
  -- This proof is written to follow the structure of the original text.
  simp [toNNReal]
  have := (mk 0 fun _ ↦ 9).toNNReal_conv.tendsto_sum_tsum_nat
  simp at this
  apply tendsto_nhds_unique _ this
  convert_to Filter.atTop.Tendsto (fun n:ℕ ↦ 1 - (10:NNReal)^(-n:ℝ)) (nhds 1) using 2 with n
  . induction n with
    | zero => simp
    | succ n hn =>
      rw [Finset.sum_range_succ, hn, Nat.cast_add, Nat.cast_one, neg_add']
      have : (10:NNReal)^(-n:ℝ) = 10^(-n-1:ℝ) * 10 := by
        rw [←rpow_add_one]; simp; norm_num
      simp [this, ←coe_inj]
      rw [NNReal.coe_sub, NNReal.coe_sub]
      . suffices h : ∀ c a : ℝ, c = 9 → 1 - a * 10 + c * a = 1 - a by apply h; norm_cast
        grind
      . apply rpow_le_one_of_one_le_of_nonpos; norm_num; linarith
      rw [←rpow_add_one]
      apply rpow_le_one_of_one_le_of_nonpos; norm_num; linarith; norm_num
  convert Filter.Tendsto.const_sub (f := fun n:ℕ ↦ (10:NNReal)^(-n:ℝ)) (c := 0) 1 _; simp
  convert tendsto_pow_atTop_nhds_zero_of_lt_one (show (1/10:NNReal) < 1 by bound) with n
  rw [←rpow_natCast, one_div, inv_rpow, rpow_neg]

inductive RealDecimal where
  | pos : NNRealDecimal → RealDecimal
  | neg : NNRealDecimal → RealDecimal

noncomputable instance RealDecimal.instCoeReal : Coe RealDecimal ℝ where
  coe := fun d ↦ match d with
    | RealDecimal.pos d => d.toNNReal
    | RealDecimal.neg d => -(d.toNNReal:ℝ)

theorem RealDecimal.surj (x:ℝ) : ∃ d:RealDecimal, x = d := by
  obtain h | h := le_or_gt 0 x
  . obtain ⟨d, hd⟩ := NNRealDecimal.surj (x.toNNReal); use pos d; simp [←hd, h]
  . obtain ⟨d, hd⟩ := NNRealDecimal.surj ((-x).toNNReal); use neg d; simp [←hd, show 0 ≤ -x by linarith]

private theorem NNRealDecimal.fracPart_tsum_le_one (d : NNRealDecimal) :
    ∑' i : ℕ, (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) ≤ 1 := by
  have h9 : (∑' i : ℕ, (9 : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ)) = 1 := by
    have h := NNRealDecimal.not_inj.2
    simpa [toNNReal, show ((9 : Digit) : ℕ) = 9 from rfl] using h.symm
  rw [← h9]
  refine d.toNNReal_conv.tsum_le_tsum (fun i ↦ ?_) (mk 0 fun _ ↦ 9).toNNReal_conv
  gcongr
  exact_mod_cast Nat.le_of_lt_succ (d.fracPart i).lt

private theorem NNRealDecimal.fracPart_tsum_eq_zero_iff (d : NNRealDecimal) :
    (∑' i : ℕ, (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 0) ↔
      ∀ i, d.fracPart i = 0 := by
  constructor
  · intro h i
    have hle : (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) ≤ 0 := by
      calc
        (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ)
          ≤ ∑' j : ℕ, (d.fracPart j : NNReal) * (10 : NNReal) ^ (-j - 1 : ℝ) :=
          d.toNNReal_conv.le_tsum i (fun _ _ ↦ by positivity)
        _ = 0 := h
    have hi : (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 0 := le_antisymm hle (by positivity)
    have hpow : (10 : NNReal) ^ (-i - 1 : ℝ) ≠ 0 := by positivity
    rw [mul_eq_zero] at hi
    obtain hzero | hpow0 := hi
    · have : (d.fracPart i : ℕ) = 0 := by exact_mod_cast hzero
      exact (Digit.inj _ _).2 this
    · exact absurd hpow0 hpow
  · intro h
    simp [h]

private theorem NNRealDecimal.fracPart_tsum_eq_one_iff (d : NNRealDecimal) :
    (∑' i : ℕ, (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 1) ↔
      ∀ i, d.fracPart i = 9 := by
  constructor
  · intro h
    have hsum1 : Summable (fun i : ℕ ↦ (d.fracPart i : ℝ) * (10 : ℝ) ^ (-i - 1 : ℝ)) := by
      simpa using NNReal.summable_coe.2 d.toNNReal_conv
    have hsum9 : Summable (fun i : ℕ ↦ (9 : ℝ) * (10 : ℝ) ^ (-i - 1 : ℝ)) := by
      simpa [show ((9 : Digit) : ℕ) = 9 from rfl] using
        NNReal.summable_coe.2 (mk 0 fun _ ↦ 9).toNNReal_conv
    have h1 : (∑' i : ℕ, (d.fracPart i : ℝ) * (10 : ℝ) ^ (-i - 1 : ℝ)) = 1 := by
      have := congrArg (fun x : NNReal ↦ (x : ℝ)) h
      simpa [NNReal.coe_tsum] using this
    have h9 : (∑' i : ℕ, (9 : ℝ) * (10 : ℝ) ^ (-i - 1 : ℝ)) = 1 := by
      have := congrArg (fun x : NNReal ↦ (x : ℝ)) NNRealDecimal.not_inj.2
      simpa [toNNReal, NNReal.coe_tsum, show ((9 : Digit) : ℕ) = 9 from rfl] using this.symm
    have hdiff : (∑' i : ℕ, ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ)) = 0 := by
      have hsub := hsum9.tsum_sub hsum1
      simp only [← sub_mul] at hsub
      rw [hsub, h9, h1, sub_self]
    have hnonneg : ∀ i : ℕ, 0 ≤ ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ) := by
      intro i
      have hle : (d.fracPart i : ℝ) ≤ 9 := by
        exact_mod_cast Nat.le_of_lt_succ (d.fracPart i).lt
      have hpow : 0 ≤ (10 : ℝ) ^ (-i - 1 : ℝ) := by positivity
      nlinarith
    have hsumdiff : Summable (fun i : ℕ ↦ ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ)) := by
      simpa [← sub_mul] using hsum9.sub hsum1
    intro i
    have hle : ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ) ≤ 0 := by
      calc
        ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ)
          ≤ ∑' j : ℕ, ((9 : ℝ) - (d.fracPart j : ℝ)) * (10 : ℝ) ^ (-j - 1 : ℝ) :=
          hsumdiff.le_tsum i (fun j _ ↦ hnonneg j)
        _ = 0 := hdiff
    have hi : ((9 : ℝ) - (d.fracPart i : ℝ)) * (10 : ℝ) ^ (-i - 1 : ℝ) = 0 :=
      le_antisymm hle (hnonneg i)
    have hpow : (10 : ℝ) ^ (-i - 1 : ℝ) ≠ 0 := by positivity
    rw [mul_eq_zero] at hi
    obtain h9eq | hpow0 := hi
    · have : (d.fracPart i : ℕ) = 9 := by
        have : (d.fracPart i : ℝ) = 9 := by linarith
        exact_mod_cast this
      exact (Digit.inj _ _).2 this
    · exact absurd hpow0 hpow
  · intro h
    have := NNRealDecimal.not_inj.2
    simpa [toNNReal, h] using this.symm

/-- Exercise B.2.2 -/
theorem RealDecimal.not_inj_one (d: RealDecimal) : (d:ℝ) = 1 ↔ (d = pos (mk 1 fun _ ↦ 0) ∨ d = pos (mk 0 fun _ ↦ 9)) := by
  -- [Exercise solution]
  constructor
  · intro hd
    cases d with
    | neg d' =>
      have hle : -(d'.toNNReal : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ d'.toNNReal := d'.toNNReal.coe_nonneg
        linarith
      change -(d'.toNNReal : ℝ) = 1 at hd
      linarith
    | pos d' =>
      change (d'.toNNReal : ℝ) = 1 at hd
      have hd' : d'.toNNReal = 1 := by exact_mod_cast hd
      have hsum : (d'.intPart : NNReal) + ∑' i, (d'.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 1 := by
        simpa [toNNReal] using hd'
      have hle1 : (d'.intPart : NNReal) ≤ 1 := by
        calc
          (d'.intPart : NNReal) ≤ (d'.intPart : NNReal) + ∑' i, (d'.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) := le_self_add
          _ = 1 := hsum
      have hint : d'.intPart ≤ 1 := by exact_mod_cast hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hint with h0 | h1
      · right
        congr 1
        have htsum : ∑' i, (d'.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 1 := by
          simpa [h0] using hsum
        have hfrac := (NNRealDecimal.fracPart_tsum_eq_one_iff d').mp htsum
        cases d'
        simp only [mk.injEq]
        exact ⟨h0, funext hfrac⟩
      · left
        congr 1
        have htsum : ∑' i : ℕ, (d'.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 0 := by
          have h1sum : (1 : NNReal) + ∑' i : ℕ, (d'.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) = 1 + 0 := by
            simpa [h1] using hsum
          exact add_left_cancel h1sum
        have hfrac := (NNRealDecimal.fracPart_tsum_eq_zero_iff d').mp htsum
        cases d'
        simp only [mk.injEq]
        exact ⟨h1, funext hfrac⟩
  · rintro (rfl | rfl)
    · change ((mk 1 fun _ ↦ 0).toNNReal : ℝ) = 1
      rw [← NNRealDecimal.not_inj.1]
      rfl
    · change ((mk 0 fun _ ↦ 9).toNNReal : ℝ) = 1
      rw [← NNRealDecimal.not_inj.2]
      rfl

/-- Exercise B.2.3 -/
abbrev TerminatingDecimal (x:ℝ) : Prop := ∃ (n:ℤ) (m:ℕ), x = n / (10:ℝ)^m

private def NNRealDecimal.shiftInt (d : NNRealDecimal) (m : ℕ) : ℕ :=
  d.intPart * 10 ^ m + ∑ i ∈ Finset.range m, (d.fracPart i : ℕ) * 10 ^ (m - 1 - i)

private def NNRealDecimal.shiftTail (d : NNRealDecimal) (m : ℕ) : NNRealDecimal :=
  mk 0 (fun j ↦ d.fracPart (m + j))

private theorem NNRealDecimal.shiftInt_succ (d : NNRealDecimal) (m : ℕ) :
    d.shiftInt (m + 1) = d.shiftInt m * 10 + (d.fracPart m : ℕ) := by
  unfold shiftInt
  rw [Finset.sum_range_succ]
  have hsum : ∑ i ∈ Finset.range m, (d.fracPart i : ℕ) * 10 ^ (m + 1 - 1 - i) =
      (∑ i ∈ Finset.range m, (d.fracPart i : ℕ) * 10 ^ (m - 1 - i)) * 10 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ]
    ring
  rw [hsum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
  ring

private theorem NNRealDecimal.shiftInt_inj {d₁ d₂ : NNRealDecimal} {m : ℕ}
    (h : d₁.shiftInt m = d₂.shiftInt m) :
    d₁.intPart = d₂.intPart ∧ ∀ i < m, d₁.fracPart i = d₂.fracPart i := by
  induction m with
  | zero =>
    simp [shiftInt] at h
    exact ⟨h, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    rw [shiftInt_succ, shiftInt_succ] at h
    have hd₁ : (d₁.fracPart m : ℕ) < 10 := (d₁.fracPart m).lt
    have hd₂ : (d₂.fracPart m : ℕ) < 10 := (d₂.fracPart m).lt
    have hshift : d₁.shiftInt m = d₂.shiftInt m := by omega
    have hdig : (d₁.fracPart m : ℕ) = (d₂.fracPart m : ℕ) := by omega
    obtain ⟨hint, hlt⟩ := ih hshift
    refine ⟨hint, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · exact hlt i him
    · exact (Digit.inj _ _).2 hdig

private def NNRealDecimal.ofShift (m N : ℕ) (c : Digit) : NNRealDecimal :=
  mk (N / 10 ^ m)
    (fun i ↦ if _ : i < m then Digit.mk (n := (N / 10 ^ (m - 1 - i)) % 10) (Nat.mod_lt _ (by decide)) else c)

private theorem NNRealDecimal.ofShift_shiftInt (m N : ℕ) (c : Digit) :
    (ofShift m N c).shiftInt m = N := by
  induction m generalizing N with
  | zero => simp [shiftInt, ofShift]
  | succ m ih =>
    rw [shiftInt_succ]
    have hprev : (ofShift (m + 1) N c).shiftInt m = (ofShift m (N / 10) c).shiftInt m := by
      unfold shiftInt ofShift
      dsimp only
      congr 1
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hi' : i < m + 1 := Nat.lt_succ_of_lt hi
        simp only [hi, hi', ↓reduceDIte, Digit.toNat_mk]
        rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hprev, ih (N / 10)]
    have hlast : ((ofShift (m + 1) N c).fracPart m : ℕ) = N % 10 := by
      simp [ofShift]
    rw [hlast]
    omega

private theorem NNRealDecimal.ofShift_fracPart_ge (m N : ℕ) (c : Digit) (j : ℕ) :
    (ofShift m N c).fracPart (m + j) = c := by
    have hnot : ¬ (m + j < m) := by omega
    simp [ofShift, hnot]

private theorem NNRealDecimal.mul_ten_pow (d : NNRealDecimal) (m : ℕ) :
    d.toNNReal * (10 : NNReal) ^ m = d.shiftInt m + (d.shiftTail m).toNNReal := by
  rw [← NNReal.coe_inj]
  have hconvR : Summable (fun i : ℕ ↦ (d.fracPart i : ℝ) * (10 : ℝ) ^ (-(i : ℝ) - 1)) := by
    have := NNReal.summable_coe.2 d.toNNReal_conv
    simpa using this
  have hsplit := (hconvR.sum_add_tsum_nat_add m).symm
  have htsum_coe : ((∑' i : ℕ, (d.fracPart i : NNReal) * (10 : NNReal) ^ (-i - 1 : ℝ) : NNReal) : ℝ) =
      ∑' i : ℕ, (d.fracPart i : ℝ) * (10 : ℝ) ^ (-(i : ℝ) - 1) := by
    rw [NNReal.coe_tsum]
    refine tsum_congr fun i ↦ ?_
    simp
  have htail_coe : ((d.shiftTail m).toNNReal : ℝ) =
      ∑' j : ℕ, (d.fracPart (m + j) : ℝ) * (10 : ℝ) ^ (-(↑(m + j) : ℝ) - 1) * (10 : ℝ) ^ m := by
    simp only [shiftTail, toNNReal, Nat.cast_zero, zero_add, NNReal.coe_tsum]
    refine tsum_congr fun j ↦ ?_
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hsum_coe : (∑ i ∈ Finset.range m, (d.fracPart i : ℝ) * (10 : ℝ) ^ (-(i : ℝ) - 1)) * (10 : ℝ) ^ m =
      ∑ i ∈ Finset.range m, (d.fracPart i : ℝ) * (10 : ℝ) ^ (m - 1 - i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_add (by norm_num)]
    have hexp : (-(i : ℝ) - 1) + (m : ℝ) = ((m - 1 - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  have hlhs : (d.toNNReal : ℝ) = (d.intPart : ℝ) + ∑' i : ℕ, (d.fracPart i : ℝ) * (10 : ℝ) ^ (-(i : ℝ) - 1) := by
    rw [toNNReal]
    push_cast
    rfl
  have hrhs : (d.shiftInt m : ℝ) = (d.intPart : ℝ) * (10 : ℝ) ^ m +
      ∑ i ∈ Finset.range m, (d.fracPart i : ℝ) * (10 : ℝ) ^ (m - 1 - i) := by
    rw [shiftInt]
    push_cast
    rfl
  push_cast
  rw [hlhs, hrhs, hsplit, add_mul, add_mul, hsum_coe, htail_coe]
  simp_rw [Nat.add_comm m]
  have htsum_mul : (∑' i : ℕ, (d.fracPart (i + m) : ℝ) * (10 : ℝ) ^ (-(↑(i + m) : ℝ) - 1)) * (10 : ℝ) ^ m =
      ∑' j : ℕ, (d.fracPart (j + m) : ℝ) * (10 : ℝ) ^ (-(↑(j + m) : ℝ) - 1) * (10 : ℝ) ^ m :=
    (((_root_.summable_nat_add_iff m).2 hconvR).tsum_mul_right ((10 : ℝ) ^ m)).symm
  rw [htsum_mul]
  ring

private theorem NNRealDecimal.eq_of_shift_eq {d₁ d₂ : NNRealDecimal} {m : ℕ}
    (hshift : d₁.shiftInt m = d₂.shiftInt m)
    (htail : ∀ j, d₁.fracPart (m + j) = d₂.fracPart (m + j)) : d₁ = d₂ := by
  obtain ⟨hint, hlt⟩ := shiftInt_inj hshift
  cases d₁
  cases d₂
  simp only [mk.injEq]
  refine ⟨hint, funext fun i ↦ ?_⟩
  by_cases hi : i < m
  · exact hlt i hi
  · rw [show i = m + (i - m) by omega]
    exact htail (i - m)

private theorem NNRealDecimal.not_inj_terminating {y : NNReal} (hy : 0 < y) (k m : ℕ)
    (hk : y * (10 : NNReal) ^ m = k) :
    ∃ p₁ p₂ : NNRealDecimal, p₁ ≠ p₂ ∧ ∀ p : NNRealDecimal, p.toNNReal = y ↔ p = p₁ ∨ p = p₂ := by
  have hk_pos : 0 < k := by
    have hmul : (0 : NNReal) < k := by
      rw [← hk]
      positivity
    exact_mod_cast hmul
  let p₁ := ofShift m k 0
  let p₂ := ofShift m (k - 1) 9
  refine ⟨p₁, p₂, ?_, ?_⟩
  · intro heq
    have h0 : p₁.fracPart m = 0 := by simpa [p₁] using ofShift_fracPart_ge m k 0 0
    have h9 : p₂.fracPart m = 9 := by simpa [p₂] using ofShift_fracPart_ge m (k - 1) 9 0
    rw [heq, h9] at h0
    exact (by decide : (9 : Digit) ≠ 0) h0
  · intro p
    have hpow_ne : (10 : NNReal) ^ m ≠ 0 := by positivity
    constructor
    · intro hp
      have hmul : (p.shiftInt m : NNReal) + (p.shiftTail m).toNNReal = k := by
        rw [← p.mul_ten_pow m, hp, hk]
      have htail_le : (p.shiftTail m).toNNReal ≤ 1 := by
        simpa [shiftTail, toNNReal] using fracPart_tsum_le_one (p.shiftTail m)
      have hle1 : p.shiftInt m ≤ k := by
        have : (p.shiftInt m : NNReal) ≤ k := by
          calc
            (p.shiftInt m : NNReal) ≤ (p.shiftInt m : NNReal) + (p.shiftTail m).toNNReal := le_self_add
            _ = k := hmul
        exact_mod_cast this
      have hle2 : k ≤ p.shiftInt m + 1 := by
        have : (k : NNReal) ≤ ((p.shiftInt m + 1 : ℕ) : NNReal) := by
          calc
            (k : NNReal) = (p.shiftInt m : NNReal) + (p.shiftTail m).toNNReal := hmul.symm
            _ ≤ (p.shiftInt m : NNReal) + 1 := by gcongr
            _ = ((p.shiftInt m + 1 : ℕ) : NNReal) := by push_cast; ring
        exact_mod_cast this
      have hcases : p.shiftInt m = k ∨ p.shiftInt m = k - 1 := by omega
      rcases hcases with hsk | hsk1
      · left
        have htail0 : (p.shiftTail m).toNNReal = 0 := by
          have : (k : NNReal) + (p.shiftTail m).toNNReal = (k : NNReal) + 0 := by
            simpa [hsk] using hmul
          exact add_left_cancel this
        have hfrac0 : ∀ j, p.fracPart (m + j) = 0 := by
          have : ∑' j : ℕ, ((p.shiftTail m).fracPart j : NNReal) * (10 : NNReal) ^ (-j - 1 : ℝ) = 0 := by
            simpa [shiftTail, toNNReal] using htail0
          exact (fracPart_tsum_eq_zero_iff (p.shiftTail m)).mp this
        refine eq_of_shift_eq (m := m) ?_ ?_
        · rw [hsk, ofShift_shiftInt]
        · intro j
          rw [hfrac0 j, ofShift_fracPart_ge]
      · right
        have htail1 : (p.shiftTail m).toNNReal = 1 := by
          have hk_split : ((k - 1 : ℕ) : NNReal) + 1 = (k : NNReal) := by
            exact_mod_cast Nat.sub_add_cancel hk_pos
          have : ((k - 1 : ℕ) : NNReal) + (p.shiftTail m).toNNReal = ((k - 1 : ℕ) : NNReal) + 1 := by
            rw [hk_split]
            simpa [hsk1] using hmul
          exact add_left_cancel this
        have hfrac9 : ∀ j, p.fracPart (m + j) = 9 := by
          have : ∑' j : ℕ, ((p.shiftTail m).fracPart j : NNReal) * (10 : NNReal) ^ (-j - 1 : ℝ) = 1 := by
            simpa [shiftTail, toNNReal] using htail1
          exact (fracPart_tsum_eq_one_iff (p.shiftTail m)).mp this
        refine eq_of_shift_eq (m := m) ?_ ?_
        · rw [hsk1, ofShift_shiftInt]
        · intro j
          rw [hfrac9 j, ofShift_fracPart_ge]
    · rintro (rfl | rfl)
      · apply mul_right_cancel₀ hpow_ne
        rw [p₁.mul_ten_pow m, hk]
        have hshift : p₁.shiftInt m = k := ofShift_shiftInt m k 0
        have htail : (p₁.shiftTail m).toNNReal = 0 := by
          have hfrac : ∀ j, (p₁.shiftTail m).fracPart j = 0 := fun j ↦ ofShift_fracPart_ge m k 0 j
          simpa [shiftTail, toNNReal] using (fracPart_tsum_eq_zero_iff (p₁.shiftTail m)).mpr hfrac
        rw [hshift, htail, add_zero]
      · apply mul_right_cancel₀ hpow_ne
        rw [p₂.mul_ten_pow m, hk]
        have hshift : p₂.shiftInt m = k - 1 := ofShift_shiftInt m (k - 1) 9
        have htail : (p₂.shiftTail m).toNNReal = 1 := by
          have hfrac : ∀ j, (p₂.shiftTail m).fracPart j = 9 := fun j ↦ ofShift_fracPart_ge m (k - 1) 9 j
          simpa [shiftTail, toNNReal] using (fracPart_tsum_eq_one_iff (p₂.shiftTail m)).mpr hfrac
        rw [hshift, htail]
        exact_mod_cast Nat.sub_add_cancel hk_pos

theorem RealDecimal.not_inj_terminating {x:ℝ} (hx: TerminatingDecimal x) : ∃ d₁ d₂:RealDecimal, d₁ ≠ d₂ ∧ ∀ d: RealDecimal, d = x ↔ d = d₁ ∨ d = d₂ := by
  -- [Exercise solution]
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · obtain ⟨n, m, hxm⟩ := hx
    have hy : 0 < (-x).toNNReal := by
      rw [Real.lt_toNNReal_iff_coe_lt]
      simpa using show (0 : ℝ) < -x by linarith
    have hnx : ((-x).toNNReal : ℝ) = ((-n : ℤ) : ℝ) / (10 : ℝ) ^ m := by
      rw [Real.coe_toNNReal _ (by linarith), hxm]
      push_cast
      ring
    have hn_pos : 0 ≤ -n := by
      have hdiv : (0 : ℝ) < ((-n : ℤ) : ℝ) / (10 : ℝ) ^ m := by
        rw [← hnx]
        linarith
      have hpow : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
      have hreal : (0 : ℝ) < ((-n : ℤ) : ℝ) := (div_pos_iff_of_pos_right hpow).mp hdiv
      exact_mod_cast le_of_lt hreal
    have hk : (-x).toNNReal * (10 : NNReal) ^ m = ((-n).toNat : NNReal) := by
      rw [← NNReal.coe_inj]
      push_cast
      rw [hnx, show (((-n).toNat : ℕ) : ℝ) = ((-n : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn_pos]
      have hpow : (10 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpow]
    obtain ⟨p₁, p₂, hpne, hpuniq⟩ := NNRealDecimal.not_inj_terminating hy (-n).toNat m hk
    refine ⟨neg p₁, neg p₂, fun h ↦ hpne (neg.inj h), fun d ↦ ?_⟩
    cases d with
    | pos p =>
      constructor
      · intro hp
        change (p.toNNReal : ℝ) = x at hp
        have hnn : (0 : ℝ) ≤ p.toNNReal := p.toNNReal.coe_nonneg
        linarith
      · rintro (h | h) <;> cases h
    | neg p =>
      have heq : (neg p : ℝ) = x ↔ p.toNNReal = (-x).toNNReal := by
        change -(p.toNNReal : ℝ) = x ↔ p.toNNReal = (-x).toNNReal
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by linarith)]
        constructor <;> intro h <;> linarith
      rw [heq, hpuniq p]
      constructor
      · rintro (rfl | rfl)
        · left; rfl
        · right; rfl
      · rintro (h | h)
        · left; exact neg.inj h
        · right; exact neg.inj h
  · refine ⟨pos (mk 0 fun _ ↦ 0), neg (mk 0 fun _ ↦ 0), by simp, fun d ↦ ?_⟩
    have hzero_iff (p : NNRealDecimal) : p.toNNReal = 0 ↔ p = mk 0 fun _ ↦ 0 := by
      constructor
      · intro hp
        rw [NNRealDecimal.toNNReal, add_eq_zero] at hp
        obtain ⟨hint, hfrac⟩ := hp
        have hint0 : p.intPart = 0 := by exact_mod_cast hint
        have hfrac0 : ∀ i, p.fracPart i = 0 := (NNRealDecimal.fracPart_tsum_eq_zero_iff p).mp hfrac
        cases p
        simp only [mk.injEq]
        exact ⟨hint0, funext hfrac0⟩
      · rintro rfl
        simp [NNRealDecimal.toNNReal]
    cases d with
    | pos p =>
      have heq : (pos p : ℝ) = 0 ↔ p.toNNReal = 0 := by
        change (p.toNNReal : ℝ) = 0 ↔ p.toNNReal = 0
        exact NNReal.coe_eq_zero
      rw [heq, hzero_iff]
      simp
    | neg p =>
      have heq : (neg p : ℝ) = 0 ↔ p.toNNReal = 0 := by
        change -(p.toNNReal : ℝ) = 0 ↔ p.toNNReal = 0
        rw [neg_eq_zero, NNReal.coe_eq_zero]
      rw [heq, hzero_iff]
      simp
  · obtain ⟨n, m, hxm⟩ := hx
    have hy : 0 < x.toNNReal := by
      rw [Real.lt_toNNReal_iff_coe_lt]
      simpa using hxpos
    have hn_pos : 0 ≤ n := by
      have hpow : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
      have hreal : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) / (10 : ℝ) ^ m := by rwa [← hxm]
        exact (div_pos_iff_of_pos_right hpow).mp this
      exact_mod_cast le_of_lt hreal
    have hk : x.toNNReal * (10 : NNReal) ^ m = (n.toNat : NNReal) := by
      rw [← NNReal.coe_inj]
      push_cast
      rw [Real.coe_toNNReal _ (le_of_lt hxpos), hxm, show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn_pos]
      have hpow : (10 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpow]
    obtain ⟨p₁, p₂, hpne, hpuniq⟩ := NNRealDecimal.not_inj_terminating hy n.toNat m hk
    refine ⟨pos p₁, pos p₂, fun h ↦ hpne (pos.inj h), fun d ↦ ?_⟩
    cases d with
    | neg p =>
      constructor
      · intro hp
        change -(p.toNNReal : ℝ) = x at hp
        have hnn : (0 : ℝ) ≤ p.toNNReal := p.toNNReal.coe_nonneg
        linarith
      · rintro (h | h) <;> cases h
    | pos p =>
      have heq : (pos p : ℝ) = x ↔ p.toNNReal = x.toNNReal := by
        change (p.toNNReal : ℝ) = x ↔ p.toNNReal = x.toNNReal
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (le_of_lt hxpos)]
      rw [heq, hpuniq p]
      constructor
      · rintro (rfl | rfl)
        · left; rfl
        · right; rfl
      · rintro (h | h)
        · left; exact pos.inj h
        · right; exact pos.inj h

private theorem NNRealDecimal.terminating_of_shiftInt_ne {p₁ p₂ : NNRealDecimal}
    (heq : p₁.toNNReal = p₂.toNNReal) (m : ℕ) (hne : p₁.shiftInt m ≠ p₂.shiftInt m) :
    TerminatingDecimal (p₁.toNNReal : ℝ) := by
  have helper : ∀ (q₁ q₂ : NNRealDecimal), q₁.toNNReal = q₂.toNNReal →
      q₁.shiftInt m < q₂.shiftInt m → TerminatingDecimal (q₁.toNNReal : ℝ) := by
    intro q₁ q₂ hq hlt
    have hmul : (q₁.shiftInt m : NNReal) + (q₁.shiftTail m).toNNReal =
        (q₂.shiftInt m : NNReal) + (q₂.shiftTail m).toNNReal := by
      rw [← q₁.mul_ten_pow m, ← q₂.mul_ten_pow m, hq]
    have htail1 : (q₁.shiftTail m).toNNReal ≤ 1 := by
      simpa [shiftTail, toNNReal] using fracPart_tsum_le_one (q₁.shiftTail m)
    have hle1 : (q₂.shiftInt m : NNReal) ≤ (q₁.shiftInt m : NNReal) + 1 := by
      calc
        (q₂.shiftInt m : NNReal) ≤ (q₂.shiftInt m : NNReal) + (q₂.shiftTail m).toNNReal := le_self_add
        _ = (q₁.shiftInt m : NNReal) + (q₁.shiftTail m).toNNReal := hmul.symm
        _ ≤ (q₁.shiftInt m : NNReal) + 1 := by gcongr
    have hnat_le : q₂.shiftInt m ≤ q₁.shiftInt m + 1 := by exact_mod_cast hle1
    have hsucc : q₂.shiftInt m = q₁.shiftInt m + 1 := by omega
    have htail2 : (q₂.shiftTail m).toNNReal = 0 := by
      have h1 : (q₁.shiftInt m : NNReal) + (q₁.shiftTail m).toNNReal ≤ (q₁.shiftInt m : NNReal) + 1 := by
        gcongr
      have h2 : (q₁.shiftInt m : NNReal) + 1 + (q₂.shiftTail m).toNNReal ≤ (q₁.shiftInt m : NNReal) + 1 := by
        simpa [hsucc, Nat.cast_add, Nat.cast_one] using hmul.symm.trans_le h1
      have hle0 : (q₂.shiftTail m).toNNReal ≤ 0 := by
        have : (q₂.shiftTail m).toNNReal + ((q₁.shiftInt m : NNReal) + 1) ≤ 0 + ((q₁.shiftInt m : NNReal) + 1) := by
          simpa [add_comm] using h2
        exact le_of_add_le_add_right this
      exact le_antisymm hle0 (by positivity)
    have hprod : q₁.toNNReal * (10 : NNReal) ^ m = q₂.shiftInt m := by
      rw [hq, q₂.mul_ten_pow m, htail2, add_zero]
    refine ⟨q₂.shiftInt m, m, ?_⟩
    have hprodR : (q₁.toNNReal : ℝ) * (10 : ℝ) ^ m = ((q₂.shiftInt m : ℤ) : ℝ) := by
      have := congrArg (fun z : NNReal ↦ (z : ℝ)) hprod
      simpa using this
    have hpow : (10 : ℝ) ^ m ≠ 0 := by positivity
    exact (eq_div_iff hpow).mpr hprodR
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact helper p₁ p₂ heq hlt
  · rw [heq]
    exact helper p₂ p₁ heq.symm hgt

theorem RealDecimal.inj_nonterminating {x:ℝ} (hx: ¬TerminatingDecimal x) : ∃! d:RealDecimal, d = x := by
  -- [Exercise solution]
  obtain ⟨d₀, hd₀⟩ := RealDecimal.surj x
  refine ⟨d₀, hd₀.symm, fun d hd ↦ ?_⟩
  have hne0 : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, 0, by simp⟩
  have hnn_uniq : ∀ {p₁ p₂ : NNRealDecimal}, p₁.toNNReal = p₂.toNNReal →
      ¬ TerminatingDecimal (p₁.toNNReal : ℝ) → p₁ = p₂ := by
    intro p₁ p₂ heq hnt
    by_contra hne
    by_cases hint : p₁.intPart = p₂.intPart
    · have hfrac : p₁.fracPart ≠ p₂.fracPart := by
        intro hf
        apply hne
        cases p₁; cases p₂
        simp only [mk.injEq]
        exact ⟨hint, hf⟩
      have hex : ∃ m, p₁.fracPart m ≠ p₂.fracPart m := by
        by_contra! hall
        exact hfrac (funext hall)
      obtain ⟨m, hm⟩ := hex
      have hshift_ne : p₁.shiftInt (m + 1) ≠ p₂.shiftInt (m + 1) := by
        intro hseq
        have := (NNRealDecimal.shiftInt_inj hseq).2 m (Nat.lt_succ_self m)
        exact hm this
      exact hnt (NNRealDecimal.terminating_of_shiftInt_ne heq (m + 1) hshift_ne)
    · have hshift_ne : p₁.shiftInt 0 ≠ p₂.shiftInt 0 := by
        simpa [NNRealDecimal.shiftInt] using hint
      exact hnt (NNRealDecimal.terminating_of_shiftInt_ne heq 0 hshift_ne)
  rcases lt_or_gt_of_ne hne0 with hxneg | hxpos
  · cases d with
    | pos p =>
      change (p.toNNReal : ℝ) = x at hd
      have hnn : (0 : ℝ) ≤ p.toNNReal := p.toNNReal.coe_nonneg
      linarith
    | neg p =>
      cases d₀ with
      | pos p₀ =>
        have hnn : (0 : ℝ) ≤ p₀.toNNReal := p₀.toNNReal.coe_nonneg
        change x = (p₀.toNNReal : ℝ) at hd₀
        linarith
      | neg p₀ =>
        change -(p.toNNReal : ℝ) = x at hd
        change x = -(p₀.toNNReal : ℝ) at hd₀
        have hp : p.toNNReal = p₀.toNNReal := by
          rw [← NNReal.coe_inj]
          linarith
        have hnt : ¬ TerminatingDecimal (p.toNNReal : ℝ) := by
          intro ⟨n, m, hnm⟩
          apply hx
          refine ⟨-n, m, ?_⟩
          rw [← hd]
          push_cast
          rw [hnm]
          ring
        rw [hnn_uniq hp hnt]
  · cases d with
    | neg p =>
      change -(p.toNNReal : ℝ) = x at hd
      have hnn : (0 : ℝ) ≤ p.toNNReal := p.toNNReal.coe_nonneg
      linarith
    | pos p =>
      cases d₀ with
      | neg p₀ =>
        have hnn : (0 : ℝ) ≤ p₀.toNNReal := p₀.toNNReal.coe_nonneg
        change x = -(p₀.toNNReal : ℝ) at hd₀
        linarith
      | pos p₀ =>
        change (p.toNNReal : ℝ) = x at hd
        change x = (p₀.toNNReal : ℝ) at hd₀
        have hp : p.toNNReal = p₀.toNNReal := by
          rw [← NNReal.coe_inj]
          linarith
        have hnt : ¬ TerminatingDecimal (p.toNNReal : ℝ) := by
          rwa [hd]
        rw [hnn_uniq hp hnt]

/-- Exercise B.2.4.  This is Corollary 8.3.4, but the intent is to rewrite the proof using the decimal system. -/
example : Uncountable ℝ := by
  -- [Exercise solution]
  rw [uncountable_iff_not_countable]
  intro hcount
  obtain ⟨f, hf⟩ := exists_surjective_nat ℝ
  choose d hd using fun n ↦ RealDecimal.surj (f n)
  let b : ℕ → Digit := fun n ↦ match d n with
    | RealDecimal.pos p => if p.fracPart n = 1 then 2 else 1
    | RealDecimal.neg _ => 1
  let p : NNRealDecimal := mk 0 b
  let x : ℝ := (RealDecimal.pos p : ℝ)
  have hb_bounds (k : ℕ) : b k = 1 ∨ b k = 2 := by
    dsimp only [b]
    cases d k with
    | neg _ => left; rfl
    | pos q =>
      by_cases h1 : q.fracPart k = 1
      · right; simp [h1]
      · left; simp [h1]
  have hx_nonterm : ¬ TerminatingDecimal x := by
    rintro ⟨N, m, hNm⟩
    have hmul : (p.shiftInt m : NNReal) + (p.shiftTail m).toNNReal = p.toNNReal * (10 : NNReal) ^ m :=
      (p.mul_ten_pow m).symm
    have hmulR : ((p.shiftInt m : ℝ)) + ((p.shiftTail m).toNNReal : ℝ) = (N : ℝ) := by
      have h1 := congrArg (fun z : NNReal ↦ (z : ℝ)) hmul
      have hx_eq : (p.toNNReal : ℝ) = x := rfl
      have hpow : (10 : ℝ) ^ m ≠ 0 := by positivity
      have hNx : x * (10 : ℝ) ^ m = (N : ℝ) := (eq_div_iff hpow).mp hNm
      push_cast at h1
      rw [hx_eq, hNx] at h1
      exact h1
    have htail_pos : (0 : ℝ) < ((p.shiftTail m).toNNReal : ℝ) := by
      have hterm_le : (b m : NNReal) * (10 : NNReal) ^ (-(0 : ℕ) - 1 : ℝ) ≤ (p.shiftTail m).toNNReal := by
        simpa [NNRealDecimal.shiftTail, NNRealDecimal.toNNReal] using
          (p.shiftTail m).toNNReal_conv.le_tsum 0 (fun _ _ ↦ by positivity)
      have hbm : (1 : NNReal) ≤ (b m : NNReal) := by
        rcases hb_bounds m with h1 | h2
        · rw [h1]
          exact_mod_cast (by decide : (1 : ℕ) ≤ 1)
        · rw [h2]
          exact_mod_cast (by decide : (1 : ℕ) ≤ 2)
      have hposNN : (0 : NNReal) < (p.shiftTail m).toNNReal := by
        calc
          (0 : NNReal) < (1 : NNReal) * (10 : NNReal) ^ (-(0 : ℕ) - 1 : ℝ) := by positivity
          _ ≤ (b m : NNReal) * (10 : NNReal) ^ (-(0 : ℕ) - 1 : ℝ) := by gcongr
          _ ≤ (p.shiftTail m).toNNReal := hterm_le
      exact_mod_cast hposNN
    have htail_lt : ((p.shiftTail m).toNNReal : ℝ) < 1 := by
      have hle : (p.shiftTail m).toNNReal ≤ 1 := by
        simpa [NNRealDecimal.shiftTail, NNRealDecimal.toNNReal] using
          NNRealDecimal.fracPart_tsum_le_one (p.shiftTail m)
      have hne : (p.shiftTail m).toNNReal ≠ 1 := by
        intro heq1
        have h9 : (p.shiftTail m).fracPart 0 = 9 := by
          have : ∑' j : ℕ, ((p.shiftTail m).fracPart j : NNReal) * (10 : NNReal) ^ (-j - 1 : ℝ) = 1 := by
            simpa [NNRealDecimal.shiftTail, NNRealDecimal.toNNReal] using heq1
          exact (NNRealDecimal.fracPart_tsum_eq_one_iff (p.shiftTail m)).mp this 0
        change b (m + 0) = 9 at h9
        rcases hb_bounds m with h1 | h2
        · rw [Nat.add_zero, h1] at h9
          exact (by decide : (1 : Digit) ≠ 9) h9
        · rw [Nat.add_zero, h2] at h9
          exact (by decide : (2 : Digit) ≠ 9) h9
      exact_mod_cast lt_of_le_of_ne hle hne
    have hlt1 : (p.shiftInt m : ℝ) < (N : ℝ) := by linarith
    have hlt2 : (N : ℝ) < (p.shiftInt m : ℝ) + 1 := by linarith
    have hlt1Z : (p.shiftInt m : ℤ) < N := by exact_mod_cast hlt1
    have hlt2Z : N < (p.shiftInt m : ℤ) + 1 := by exact_mod_cast hlt2
    omega
  obtain ⟨n, hn⟩ := hf x
  have huniq := RealDecimal.inj_nonterminating hx_nonterm
  have hd_eq : d n = RealDecimal.pos p := by
    have h1 : (d n : ℝ) = x := by rw [← hd n, hn]
    have h2 : (RealDecimal.pos p : ℝ) = x := rfl
    exact huniq.unique h1 h2
  have hdiff : b n ≠ p.fracPart n := by
    dsimp only [b]
    rw [hd_eq]
    by_cases h1 : p.fracPart n = 1
    · simp [h1]
      decide
    · simp [h1]
      exact fun h ↦ h1 ((Digit.inj _ _).2 h.symm)
  exact hdiff rfl


end AppendixB
