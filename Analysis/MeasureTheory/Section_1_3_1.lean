import Analysis.MeasureTheory.Section_1_2_3
import Analysis.Misc.NatBitwise

/-!
# Introduction to Measure Theory, Section 1.3.1: Integration of simple functions

A companion to (the introduction to) Section 1.3.1 of the book "An introduction to Measure Theory".

-/

-- some tools to convert between EReal-valued, ℝ-valued, and ℂ-valued functions

def EReal.abs_fun {X Y:Type*} [RCLike Y] (f: X → Y) : X → EReal := fun x ↦ ‖f x‖.toEReal
def Complex.re_fun {X:Type*} (f: X → ℂ) : X → ℝ := fun x ↦ Complex.re (f x)
def Complex.im_fun {X:Type*} (f: X → ℂ) : X → ℝ := fun x ↦ Complex.im (f x)
def Complex.conj_fun {X:Type*} (f: X → ℂ) : X → ℂ := fun x ↦ starRingEnd ℂ (f x)
def EReal.pos_fun {X:Type*} (f: X → ℝ) : X → EReal := fun x ↦ (max (f x) 0).toEReal
def EReal.neg_fun {X:Type*} (f: X → ℝ) : X → EReal := fun x ↦ (max (-f x) 0).toEReal
def Real.complex_fun {X:Type*} (f: X → ℝ) : X → ℂ := fun x ↦ Complex.ofReal (f x)
def Real.EReal_fun {X:Type*} (f: X → ℝ) : X → EReal := fun x ↦ Real.toEReal (f x)

noncomputable def EReal.indicator {X:Type*} (A: Set X) : X → EReal := Real.EReal_fun A.indicator'

theorem EReal.indicator_of_mem {X:Type*} {A: Set X} {x:X} (h: x ∈ A) : EReal.indicator A x = 1 := by
  simp [EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem h]

theorem EReal.indicator_of_notMem {X:Type*} {A: Set X} {x:X} (h: x ∉ A) : EReal.indicator A x = 0 := by
  simp [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem h]

theorem EReal.indicator_eq_comp {X:Type*} (A: Set X) : EReal.indicator A = Real.toEReal ∘ A.indicator' := rfl

noncomputable def Complex.indicator {X:Type*} (A: Set X) : X → ℂ := Real.complex_fun A.indicator'

/-- Definition 1.3.2 -/
def UnsignedSimpleFunction {d:ℕ} (f: EuclideanSpace' d → EReal) : Prop := ∃ (k:ℕ) (c: Fin k → EReal) (E: Fin k → Set (EuclideanSpace' d)),
  (∀ i, LebesgueMeasurable (E i) ∧ c i ≥ 0) ∧ f = ∑ i, (c i) • (EReal.indicator (E i))

def RealSimpleFunction {d:ℕ} (f: EuclideanSpace' d → ℝ) : Prop := ∃ (k:ℕ) (c: Fin k → ℝ) (E: Fin k → Set (EuclideanSpace' d)),
  (∀ i, LebesgueMeasurable (E i)) ∧ f = ∑ i, (c i) • (E i).indicator'

def ComplexSimpleFunction {d:ℕ} (f: EuclideanSpace' d → ℂ) : Prop := ∃ (k:ℕ) (c: Fin k → ℂ) (E: Fin k → Set (EuclideanSpace' d)),
  (∀ i, LebesgueMeasurable (E i)) ∧ f = ∑ i, (c i) • (Complex.indicator (E i))

-- TODO: coercions between these concepts, and vector space structure on real and complex simple functions (and cone structure on unsigned simple functions).


@[coe]
abbrev RealSimpleFunction.toComplex {d:ℕ} (f: EuclideanSpace' d → ℝ) (df: RealSimpleFunction f) : ComplexSimpleFunction (Real.complex_fun f) := by
  obtain ⟨k, c, E, hmes, heq⟩ := df
  use k, fun i => Complex.ofReal (c i), E
  constructor
  · exact hmes
  · ext x
    simp only [Real.complex_fun, Complex.indicator, heq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_sum]
    congr 1
    ext i
    exact Complex.ofReal_mul (c i) ((E i).indicator' x)

instance RealSimpleFunction.coe_complex {d:ℕ} (f: EuclideanSpace' d → ℝ) : Coe (RealSimpleFunction f) (ComplexSimpleFunction (Real.complex_fun f)) := {
  coe := RealSimpleFunction.toComplex f
}


lemma UnsignedSimpleFunction.add {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) (hg: UnsignedSimpleFunction g) : UnsignedSimpleFunction (f + g) := by
  obtain ⟨k₁, c₁, E₁, ⟨hmes₁, heq₁⟩⟩ := hf
  obtain ⟨k₂, c₂, E₂, ⟨hmes₂, heq₂⟩⟩ := hg
  use k₁ + k₂, fun i => if h : i < k₁ then c₁ ⟨i, h⟩ else c₂ ⟨i - k₁, by omega⟩,
       fun i => if h : i < k₁ then E₁ ⟨i, h⟩ else E₂ ⟨i - k₁, by omega⟩
  constructor
  · intro i
    split_ifs with h
    · exact hmes₁ ⟨i, h⟩
    · exact hmes₂ ⟨i - k₁, by omega⟩
  · ext x
    rw [heq₁, heq₂]
    simp [Fin.sum_univ_add]

private lemma EReal.indicator_nonneg' {X:Type*} (A: Set X) (x : X) : 0 ≤ EReal.indicator A x := by
  simp only [EReal.indicator, Real.EReal_fun]
  exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)

lemma UnsignedSimpleFunction.smul {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) {a: EReal} (ha: a ≥ 0) : UnsignedSimpleFunction (a • f) := by
  obtain ⟨k, c, E, ⟨hmes, heq⟩⟩ := hf
  use k, fun i => a * (c i), E
  constructor
  · intro i
    exact ⟨hmes i |>.1, mul_nonneg ha (hmes i |>.2)⟩
  · rw [heq]
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [EReal.mul_finset_sum_of_nonneg k a (fun i => (c i) * EReal.indicator (E i) x)
        (fun i => mul_nonneg (hmes i |>.2) (EReal.indicator_nonneg' (E i) x))]
    congr 1
    ext i
    rw [mul_assoc]

lemma RealSimpleFunction.add {d:ℕ} {f g: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) (hg: RealSimpleFunction g) : RealSimpleFunction (f + g) := by
  obtain ⟨k₁, c₁, E₁, ⟨hmes₁, heq₁⟩⟩ := hf
  obtain ⟨k₂, c₂, E₂, ⟨hmes₂, heq₂⟩⟩ := hg
  use k₁ + k₂, fun i => if h : i < k₁ then c₁ ⟨i, h⟩ else c₂ ⟨i - k₁, by omega⟩,
       fun i => if h : i < k₁ then E₁ ⟨i, h⟩ else E₂ ⟨i - k₁, by omega⟩
  constructor
  · intro i
    split_ifs with h
    · exact hmes₁ ⟨i, h⟩
    · exact hmes₂ ⟨i - k₁, by omega⟩
  · ext x
    rw [heq₁, heq₂]
    simp [Fin.sum_univ_add]

lemma ComplexSimpleFunction.add {d:ℕ} {f g: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) (hg: ComplexSimpleFunction g) : ComplexSimpleFunction (f + g) := by
  obtain ⟨k₁, c₁, E₁, ⟨hmes₁, heq₁⟩⟩ := hf
  obtain ⟨k₂, c₂, E₂, ⟨hmes₂, heq₂⟩⟩ := hg
  use k₁ + k₂, fun i => if h : i < k₁ then c₁ ⟨i, h⟩ else c₂ ⟨i - k₁, by omega⟩,
       fun i => if h : i < k₁ then E₁ ⟨i, h⟩ else E₂ ⟨i - k₁, by omega⟩
  constructor
  · intro i
    split_ifs with h
    · exact hmes₁ ⟨i, h⟩
    · exact hmes₂ ⟨i - k₁, by omega⟩
  · ext x
    rw [heq₁, heq₂]
    simp [Fin.sum_univ_add]

lemma RealSimpleFunction.smul {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) (a: ℝ)  : RealSimpleFunction (a • f) := by
  obtain ⟨k, c, E, ⟨hmes, heq⟩⟩ := hf
  use k, fun i => a * (c i), E
  constructor
  · intro i
    exact hmes i
  · rw [heq]
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1
    ext i
    rw [mul_assoc]

lemma ComplexSimpleFunction.smul {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) (a: ℂ)  : ComplexSimpleFunction (a • f) := by
  obtain ⟨k, c, E, ⟨hmes, heq⟩⟩ := hf
  use k, fun i => a * (c i), E
  constructor
  · intro i
    exact hmes i
  · rw [heq]
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1
    ext i
    rw [mul_assoc]

private lemma Complex.indicator_conj {X:Type*} (A: Set X) (x : X) :
    starRingEnd ℂ (Complex.indicator A x) = Complex.indicator A x := by
  simp only [Complex.indicator, Real.complex_fun]
  exact Complex.conj_ofReal _

lemma ComplexSimpleFunction.conj {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : ComplexSimpleFunction (Complex.conj_fun f) := by
  obtain ⟨k, c, E, ⟨hmes, heq⟩⟩ := hf
  use k, fun i => starRingEnd ℂ (c i), E
  constructor
  · intro i
    exact hmes i
  · rw [heq]
    ext x
    simp only [Complex.conj_fun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum]
    congr 1
    ext i
    rw [map_mul, Complex.indicator_conj]

noncomputable def UnsignedSimpleFunction.integ {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) : EReal := ∑ i, (hf.choose_spec.choose i) * Lebesgue_measure (hf.choose_spec.choose_spec.choose i)

/-! ## Helper lemmas for Lemma 1.3.4

The proof uses a Venn diagram argument: given two representations of the same simple function,
we partition R^d into atoms (intersections of all sets and their complements), express each
original set as a disjoint union of atoms, and use finite additivity of Lebesgue measure.
-/

namespace UnsignedSimpleFunction.IntegralWellDef

open scoped Classical

/-- {given -show}`k, k'` Given families of sets indexed by {lean}`Fin k` and {lean}`Fin k'`, an atom is determined by
    a choice of “in” or “out” for each set. We encode this as a {lean}`Fin (2^(k+k'))` index. -/
def atomMembership (_k _k' : ℕ) (n : ℕ) (i : ℕ) : Bool := (n / 2^i) % 2 = 1

lemma atomMembership_eq_testBit (k k' n i : ℕ) : atomMembership k k' n i = n.testBit i := by
  simp only [atomMembership, Nat.testBit_eq_decide_div_mod_eq]

/-- The atom indexed by n is the intersection over all $`i` of ($`E_i` if bit $`i` is 1, else $`E_i^c`) -/
def atom {X : Type*} {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (n : Fin (2^(k+k'))) : Set X :=
  {x | (∀ i : Fin k, atomMembership k k' n i ↔ x ∈ E i) ∧
       (∀ i : Fin k', atomMembership k k' n (k + i) ↔ x ∈ E' i)}

/-- Atoms are pairwise disjoint -/
lemma atom_pairwiseDisjoint {X : Type*} {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) :
    Set.univ.PairwiseDisjoint (atom E E') := by
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [atom, Set.mem_ofPred_eq, atomMembership_eq_testBit] at hxi hxj
  -- If i ≠ j, they differ in some bit
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  obtain ⟨bit, hbit⟩ := Nat.exists_testBit_ne_of_ne hne
  -- The bit must be < k + k' since both i, j < 2^(k+k')
  have hi_lt : i.val < 2^(k + k') := i.isLt
  have hj_lt : j.val < 2^(k + k') := j.isLt
  have hbit_bound : bit < k + k' := by
    by_contra h
    push Not at h
    have hi_false : i.val.testBit bit = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi_lt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h))
    have hj_false : j.val.testBit bit = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj_lt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h))
    exact hbit (hi_false.trans hj_false.symm)
  -- Now we know bit < k + k', so it indexes into E or E'
  by_cases hbit_k : bit < k
  · -- bit indexes into E
    have hi_iff := hxi.1 ⟨bit, hbit_k⟩
    have hj_iff := hxj.1 ⟨bit, hbit_k⟩
    -- hxi and hxj both give x ∈ E ⟨bit, _⟩ ↔ testBit = true
    -- But i and j have different bits, so one says x ∈ E and the other says x ∉ E
    cases h_i : i.val.testBit bit <;> cases h_j : j.val.testBit bit
    · exact hbit (h_i.trans h_j.symm)
    · have hx_in : x ∈ E ⟨bit, hbit_k⟩ := hj_iff.mp h_j
      have hx_out : x ∉ E ⟨bit, hbit_k⟩ := fun h => by simp [hi_iff.mpr h] at h_i
      exact hx_out hx_in
    · have hx_in : x ∈ E ⟨bit, hbit_k⟩ := hi_iff.mp h_i
      have hx_out : x ∉ E ⟨bit, hbit_k⟩ := fun h => by simp [hj_iff.mpr h] at h_j
      exact hx_out hx_in
    · exact hbit (h_i.trans h_j.symm)
  · -- bit indexes into E' (bit ∈ [k, k+k'))
    have hbit_k' : bit - k < k' := by omega
    have h_add : k + (bit - k) = bit := by omega
    have hi_iff := hxi.2 ⟨bit - k, hbit_k'⟩
    have hj_iff := hxj.2 ⟨bit - k, hbit_k'⟩
    simp only [h_add] at hi_iff hj_iff
    cases h_i : i.val.testBit bit <;> cases h_j : j.val.testBit bit
    · exact hbit (h_i.trans h_j.symm)
    · have hx_in : x ∈ E' ⟨bit - k, hbit_k'⟩ := hj_iff.mp h_j
      have hx_out : x ∉ E' ⟨bit - k, hbit_k'⟩ := fun h => by simp [hi_iff.mpr h] at h_i
      exact hx_out hx_in
    · have hx_in : x ∈ E' ⟨bit - k, hbit_k'⟩ := hi_iff.mp h_i
      have hx_out : x ∉ E' ⟨bit - k, hbit_k'⟩ := fun h => by simp [hj_iff.mpr h] at h_j
      exact hx_out hx_in
    · exact hbit (h_i.trans h_j.symm)

/-- Sum of powers of 2 up to n equals 2^n - 1 -/
private lemma sum_pow_two_range (n : ℕ) : ∑ i ∈ Finset.range n, (2:ℕ)^i = 2^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h : 1 ≤ 2^n := Nat.one_le_two_pow
    omega

/-- For any subset of {lean}`Fin k`, sum of {given -show (type := "Fin k")}`j` {lean}`2^j.val` is less than {lean}`2^k` -/
private lemma sum_pow_two_fin_lt {k : ℕ} {s : Finset (Fin k)} :
    s.sum (fun j => (2:ℕ)^j.val) < 2^k := by
  have h1 : s.sum (fun j => (2:ℕ)^j.val) ≤ Finset.univ.sum (fun j : Fin k => (2:ℕ)^j.val) := by
    apply Finset.sum_le_sum_of_subset
    exact Finset.subset_univ s
  have h2 : Finset.univ.sum (fun j : Fin k => (2:ℕ)^j.val) = ∑ i ∈ Finset.range k, 2^i := by
    rw [Fin.sum_univ_eq_sum_range]
  have h3 : ∑ i ∈ Finset.range k, (2:ℕ)^i = 2^k - 1 := sum_pow_two_range k
  have h4 : 2^k - 1 < 2^k := Nat.sub_lt Nat.one_le_two_pow Nat.one_pos
  omega

/-- Helper: construct atom index from membership pattern.
    The atom index encodes x's membership in each set as bits. -/
noncomputable def atomIndexOf {X : Type*} [DecidableEq X] {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (x : X) : ℕ :=
  (Finset.univ.filter fun j : Fin k => x ∈ E j).sum (fun j => 2^j.val) +
  (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => 2^(k + j'.val))

/-- The atom index is bounded by 2^(k+k') -/
lemma atomIndexOf_lt {X : Type*} [DecidableEq X] {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (x : X) :
    atomIndexOf E E' x < 2^(k+k') := by
  unfold atomIndexOf
  have hpart1 : (Finset.univ.filter fun j : Fin k => x ∈ E j).sum (fun j => (2:ℕ)^j.val) < 2^k :=
    sum_pow_two_fin_lt
  have hpart2_inner : (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) < 2^k' :=
    sum_pow_two_fin_lt
  have hrw : (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^(k + j'.val)) =
             2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) := by
    rw [Finset.mul_sum]
    congr 1; ext j'; rw [pow_add]
  rw [hrw]
  have h2k_pos : 0 < 2^k := Nat.two_pow_pos k
  have hpart2 : 2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) < 2^(k+k') := by
    calc 2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val)
        < 2^k * 2^k' := (Nat.mul_lt_mul_left h2k_pos).mpr hpart2_inner
      _ = 2^(k+k') := by rw [← pow_add]
  -- Use tight bounds: sum1 ≤ 2^k - 1, sum2 ≤ 2^k * (2^k' - 1) = 2^(k+k') - 2^k
  -- So sum1 + sum2 ≤ (2^k - 1) + (2^(k+k') - 2^k) = 2^(k+k') - 1 < 2^(k+k')
  have hpart1_le : (Finset.univ.filter fun j : Fin k => x ∈ E j).sum (fun j => (2:ℕ)^j.val) ≤ 2^k - 1 :=
    Nat.le_sub_one_of_lt hpart1
  have hpart2_le : 2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) ≤ 2^(k+k') - 2^k := by
    have inner_le : (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) ≤ 2^k' - 1 :=
      Nat.le_sub_one_of_lt hpart2_inner
    calc 2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val)
        ≤ 2^k * (2^k' - 1) := Nat.mul_le_mul_left _ inner_le
      _ = 2^k * 2^k' - 2^k := by rw [Nat.mul_sub_one]
      _ = 2^(k+k') - 2^k := by rw [pow_add]
  have h2k_le : 2^k ≤ 2^(k+k') := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k k')
  calc (Finset.univ.filter fun j : Fin k => x ∈ E j).sum (fun j => (2:ℕ)^j.val) +
       2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val)
      ≤ (2^k - 1) + (2^(k+k') - 2^k) := Nat.add_le_add hpart1_le hpart2_le
    _ = 2^(k+k') - 1 := by omega
    _ < 2^(k+k') := Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)

/-- The atom index has bit j set iff x ∈ E j -/
lemma atomIndexOf_testBit_E {X : Type*} [DecidableEq X] {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (x : X) (j : Fin k) :
    (atomIndexOf E E' x).testBit j.val ↔ x ∈ E j := by
  unfold atomIndexOf
  -- atomIndexOf = Part1 + Part2 where Part2 = 2^k * (inner sum)
  have hrw : (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^(k + j'.val)) =
             2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) := by
    rw [Finset.mul_sum]; congr 1; ext j'; rw [pow_add]
  rw [hrw]
  -- Use testBit_two_pow_mul_add: for j.val < k and Part1 < 2^k, testBit j only looks at Part1
  have hpart1_lt : (Finset.univ.filter fun i : Fin k => x ∈ E i).sum (fun i => (2:ℕ)^i.val) < 2^k :=
    sum_pow_two_fin_lt
  rw [add_comm, Nat.testBit_two_pow_mul_add _ hpart1_lt, ite_eq_left j.isLt]
  -- Now show: Part1.testBit j.val ↔ x ∈ E j
  rw [Nat.testBit_sum_pow_two_fin]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The atom index has bit (k+j) set iff x ∈ E' j -/
lemma atomIndexOf_testBit_E' {X : Type*} [DecidableEq X] {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (x : X) (j : Fin k') :
    (atomIndexOf E E' x).testBit (k + j.val) ↔ x ∈ E' j := by
  unfold atomIndexOf
  have hrw : (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^(k + j'.val)) =
             2^k * (Finset.univ.filter fun j' : Fin k' => x ∈ E' j').sum (fun j' => (2:ℕ)^j'.val) := by
    rw [Finset.mul_sum]; congr 1; ext j'; rw [pow_add]
  rw [hrw]
  -- Use testBit_two_pow_mul_add: for k + j.val ≥ k and Part1 < 2^k
  have hpart1_lt : (Finset.univ.filter fun i : Fin k => x ∈ E i).sum (fun i => (2:ℕ)^i.val) < 2^k :=
    sum_pow_two_fin_lt
  rw [add_comm, Nat.testBit_two_pow_mul_add _ hpart1_lt]
  have hge : ¬ (k + j.val < k) := by omega
  rw [ite_eq_right hge]
  -- Now show: Part2_inner.testBit ((k + j.val) - k) ↔ x ∈ E' j
  have hsub : (k + j.val) - k = j.val := Nat.add_sub_cancel_left k j.val
  rw [hsub, Nat.testBit_sum_pow_two_fin]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Original set E\_i is the union of atoms where bit i is 1 -/
lemma set_eq_biUnion_atoms {X : Type*} {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (i : Fin k) :
    E i = ⋃ n ∈ {n : Fin (2^(k+k')) | atomMembership k k' n i}, atom E E' n := by
  classical
  ext x
  constructor
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    -- Construct the atom index from x's membership pattern
    let n : Fin (2^(k+k')) := ⟨atomIndexOf E E' x, atomIndexOf_lt E E' x⟩
    refine ⟨n, ?_, ?_⟩
    · -- Show atomMembership k k' n i = true
      rw [atomMembership_eq_testBit]
      simp only [n, atomIndexOf_testBit_E E E' x i]
      exact hx
    · -- Show x ∈ atom E E' n
      simp only [atom, Set.mem_ofPred_eq, n]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [atomMembership_eq_testBit, atomIndexOf_testBit_E E E' x j]
      · rw [atomMembership_eq_testBit, atomIndexOf_testBit_E' E E' x j]
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨n, hn_bit, hx_atom⟩ := hx
    exact (hx_atom.1 i).mp hn_bit

/-- Original set E'\_i is the union of atoms where bit (k+i) is 1 -/
lemma set_eq_biUnion_atoms' {X : Type*} {k k' : ℕ} (E : Fin k → Set X) (E' : Fin k' → Set X) (i : Fin k') :
    E' i = ⋃ n ∈ {n : Fin (2^(k+k')) | atomMembership k k' n (k + i)}, atom E E' n := by
  classical
  ext x
  constructor
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    let n : Fin (2^(k+k')) := ⟨atomIndexOf E E' x, atomIndexOf_lt E E' x⟩
    refine ⟨n, ?_, ?_⟩
    · rw [atomMembership_eq_testBit]
      simp only [n, atomIndexOf_testBit_E' E E' x i]
      exact hx
    · simp only [atom, Set.mem_ofPred_eq, n]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [atomMembership_eq_testBit, atomIndexOf_testBit_E E E' x j]
      · rw [atomMembership_eq_testBit, atomIndexOf_testBit_E' E E' x j]
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨n, hn_bit, hx_atom⟩ := hx
    exact (hx_atom.2 i).mp hn_bit

/-- Atoms are measurable if the original sets are -/
lemma atom_measurable {d k k' : ℕ} {E : Fin k → Set (EuclideanSpace' d)} {E' : Fin k' → Set (EuclideanSpace' d)}
    (hE : ∀ i, LebesgueMeasurable (E i)) (hE' : ∀ i, LebesgueMeasurable (E' i)) (n : Fin (2^(k+k'))) :
    LebesgueMeasurable (atom E E' n) := by
  -- The atom is an intersection of sets of the form E_i or (E_i)ᶜ
  -- Rewrite atom as intersection
  have hatom_eq : atom E E' n =
      (⋂ i : Fin k, if atomMembership k k' n i then E i else (E i)ᶜ) ∩
      (⋂ i : Fin k', if atomMembership k k' n (k + i) then E' i else (E' i)ᶜ) := by
    ext x
    simp only [atom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro ⟨h1, h2⟩
      constructor
      · intro i
        by_cases hbit : atomMembership k k' n i
        · simp only [hbit, ↓reduceIte]
          exact (h1 i).mp hbit
        · simp only [hbit]
          exact fun hx => hbit ((h1 i).mpr hx)
      · intro i
        by_cases hbit : atomMembership k k' n (k + i)
        · simp only [hbit, ↓reduceIte]
          exact (h2 i).mp hbit
        · simp only [hbit]
          exact fun hx => hbit ((h2 i).mpr hx)
    · intro ⟨h1, h2⟩
      constructor
      · intro i
        specialize h1 i
        by_cases hbit : atomMembership k k' n i
        · simp only [hbit, ↓reduceIte] at h1
          exact ⟨fun _ => h1, fun _ => hbit⟩
        · simp only [hbit] at h1
          exact ⟨fun hf => (hbit hf).elim, fun hx => (h1 hx).elim⟩
      · intro i
        specialize h2 i
        by_cases hbit : atomMembership k k' n (k + i)
        · simp only [hbit, ↓reduceIte] at h2
          exact ⟨fun _ => h2, fun _ => hbit⟩
        · simp only [hbit] at h2
          exact ⟨fun hf => (hbit hf).elim, fun hx => (h2 hx).elim⟩
  rw [hatom_eq]
  -- Now show the intersection is measurable
  -- Each component is E i or (E i)ᶜ, both measurable
  -- Finite intersection of measurable sets is measurable
  apply LebesgueMeasurable.inter
  · -- First part: ⋂ i : Fin k, ... (finite intersection of measurable sets)
    apply LebesgueMeasurable.finite_inter
    intro i
    by_cases h : atomMembership k k' n i
    · simp only [h]; exact hE i
    · simp only [h]; exact (hE i).complement
  · -- Second part: ⋂ i : Fin k', ... (finite intersection of measurable sets)
    apply LebesgueMeasurable.finite_inter
    intro i
    by_cases h : atomMembership k k' n (k + i)
    · simp only [h]; exact hE' i
    · simp only [h]; exact (hE' i).complement

/-- Indicator function evaluates to c if x ∈ E -/
lemma indicator_mul_mem {d : ℕ} (E : Set (EuclideanSpace' d)) (c : EReal) (x : EuclideanSpace' d)
    (h : x ∈ E) : c * (EReal.indicator E x) = c := by
  simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem h, EReal.coe_one, mul_one]

/-- Indicator function evaluates to 0 if x ∉ E -/
lemma indicator_mul_not_mem {d : ℕ} (E : Set (EuclideanSpace' d)) (c : EReal) (x : EuclideanSpace' d)
    (h : x ∉ E) : c * (EReal.indicator E x) = 0 := by
  simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem h, EReal.coe_zero, mul_zero]

/-- The weighted measure sum for a representation -/
noncomputable def weightedMeasureSum {d k : ℕ} (c : Fin k → EReal) (E : Fin k → Set (EuclideanSpace' d)) : EReal :=
  ∑ i, (c i) * Lebesgue_measure (E i)

/-- Core lemma: Two representations of the same function give the same weighted measure sum.
    This is the heart of Lemma 1.3.4 (Venn diagram argument). -/
lemma weightedMeasureSum_eq_of_eq {d k k' : ℕ}
    {c : Fin k → EReal} {E : Fin k → Set (EuclideanSpace' d)}
    {c' : Fin k' → EReal} {E' : Fin k' → Set (EuclideanSpace' d)}
    (hmes : ∀ i, LebesgueMeasurable (E i)) (hmes' : ∀ i, LebesgueMeasurable (E' i))
    (hnonneg : ∀ i, c i ≥ 0) (hnonneg' : ∀ i, c' i ≥ 0)
    (heq : ∑ i, (c i) • (EReal.indicator (E i)) = ∑ i, (c' i) • (EReal.indicator (E' i))) :
    weightedMeasureSum c E = weightedMeasureSum c' E' := by
  -- The proof uses the Venn diagram/atom argument
  -- 1. For any x in a non-empty atom A_n, evaluate heq at x:
  --    sum_{i : x ∈ E_i} c_i = sum_{j : x ∈ E'_j} c'_j
  -- 2. The membership in E_i for x ∈ A_n is determined by bit i of n
  -- 3. Multiply by m(A_n) and sum over all atoms
  -- 4. Swap order of summation to get the result

  -- Define atom measures
  let atomMeas : Fin (2^(k+k')) → EReal := fun n => Lebesgue_measure (atom E E' n)

  -- Atoms are measurable
  have hatom_mes : ∀ n, LebesgueMeasurable (atom E E' n) := atom_measurable hmes hmes'

  -- Step 1: For any point in an atom, the pointwise sums are equal
  have hpoint : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n,
      ∑ i : Fin k, (c i) * (EReal.indicator (E i) x) = ∑ i : Fin k', (c' i) * (EReal.indicator (E' i) x) := by
    intro n x hx
    have := congr_fun heq x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this

  -- Step 2: In atom n, membership in E_i is determined by bit i
  have hmem_E : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n, ∀ i : Fin k,
      (x ∈ E i) ↔ atomMembership k k' n i := by
    intro n x hx i
    exact (hx.1 i).symm

  have hmem_E' : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n, ∀ i : Fin k',
      (x ∈ E' i) ↔ atomMembership k k' n (k + i) := by
    intro n x hx i
    exact (hx.2 i).symm

  -- Step 3: The pointwise sum simplifies based on bit pattern
  have hsum_simp : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n,
      ∑ i : Fin k, (c i) * (EReal.indicator (E i) x) = ∑ i : Fin k, if atomMembership k k' n i then c i else 0 := by
    intro n x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : atomMembership k k' n i
    · simp only [h]
      have hx_in : x ∈ E i := (hmem_E n x hx i).mpr h
      exact indicator_mul_mem (E i) (c i) x hx_in
    · simp only [h]
      have hx_out : x ∉ E i := fun hc => h ((hmem_E n x hx i).mp hc)
      exact indicator_mul_not_mem (E i) (c i) x hx_out

  have hsum_simp' : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n,
      ∑ i : Fin k', (c' i) * (EReal.indicator (E' i) x) = ∑ i : Fin k', if atomMembership k k' n (k + i) then c' i else 0 := by
    intro n x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : atomMembership k k' n (k + i)
    · simp only [h]
      have hx_in : x ∈ E' i := (hmem_E' n x hx i).mpr h
      exact indicator_mul_mem (E' i) (c' i) x hx_in
    · simp only [h]
      have hx_out : x ∉ E' i := fun hc => h ((hmem_E' n x hx i).mp hc)
      exact indicator_mul_not_mem (E' i) (c' i) x hx_out

  -- Step 4: For non-empty atoms, the bit-pattern sums are equal
  have hbit_eq : ∀ n : Fin (2^(k+k')), (atom E E' n).Nonempty →
      (∑ i : Fin k, if atomMembership k k' n i = true then c i else 0 : EReal) =
      (∑ i : Fin k', if atomMembership k k' n (k + i) = true then c' i else 0 : EReal) := by
    intro n ⟨x, hx⟩
    rw [← hsum_simp n x hx, ← hsum_simp' n x hx]
    exact hpoint n x hx

  -- Step 5: E_i = union of atoms where bit i = 1
  have hE_decomp : ∀ i : Fin k, E i = ⋃ n ∈ {n : Fin (2^(k+k')) | atomMembership k k' n i}, atom E E' n :=
    fun i => set_eq_biUnion_atoms E E' i

  -- Step 6: Use finite additivity (this requires showing atoms are disjoint and measurable)
  -- m(E_i) = sum over atoms where bit i = 1 of m(atom)
  have hmes_decomp : ∀ i : Fin k, Lebesgue_measure (E i) =
      ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0 := by
    intro i
    -- Define a modified atom family: atom' n = atom n if bit i is 1, else ∅
    let atom' : Fin (2^(k+k')) → Set (EuclideanSpace' d) := fun n =>
      if atomMembership k k' n i then atom E E' n else ∅
    -- E i = ⋃ n, atom' n (because atoms with bit 0 contribute nothing)
    have hE_eq : E i = ⋃ n, atom' n := by
      rw [hE_decomp i]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro ⟨n, hn, hx⟩
        use n
        simp only [atom', hn, ite_true]
        exact hx
      · intro ⟨n, hx⟩
        simp only [atom'] at hx
        by_cases hn : atomMembership k k' n i
        · simp only [hn, ite_true] at hx
          exact ⟨n, hn, hx⟩
        · simp only [hn] at hx
          exact False.elim hx
    -- atom' is pairwise disjoint
    have hdisj' : Set.univ.PairwiseDisjoint atom' := by
      intro i₁ _ i₂ _ hi
      simp only [Function.onFun, atom']
      by_cases h1 : atomMembership k k' i₁ i <;> by_cases h2 : atomMembership k k' i₂ i
      · simp only [h1, h2, ite_true]
        exact atom_pairwiseDisjoint E E' (by trivial : i₁ ∈ Set.univ) (by trivial) hi
      · simp only [h1, h2, ite_true]
        rw [Set.disjoint_left]; intro _ _; simp
      · simp only [h1, h2, ite_true]
        rw [Set.disjoint_left]; simp
      · simp only [h1, h2]
        rw [Set.disjoint_left]; simp
    -- atom' is measurable
    have hmes'_atom : ∀ n, LebesgueMeasurable (atom' n) := by
      intro n
      simp only [atom']
      by_cases h : atomMembership k k' n i
      · simp only [h, ite_true]; exact hatom_mes n
      · simp only [h]; exact LebesgueMeasurable.empty
    -- Apply finite additivity
    calc Lebesgue_measure (E i) = Lebesgue_measure (⋃ n, atom' n) := by rw [hE_eq]
      _ = ∑' n, Lebesgue_measure (atom' n) := Lebesgue_measure.finite_union hmes'_atom hdisj'
      _ = ∑ n : Fin (2^(k+k')), Lebesgue_measure (atom' n) := tsum_fintype _
      _ = ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0 := by
          congr 1; funext n; simp only [atom']
          by_cases h : atomMembership k k' n i
          · simp only [h, ite_true]; rfl
          · simp only [h]; exact Lebesgue_measure.empty

  have hE'_decomp : ∀ i : Fin k', E' i = ⋃ n ∈ {n : Fin (2^(k+k')) | atomMembership k k' n (k + i)}, atom E E' n :=
    fun i => set_eq_biUnion_atoms' E E' i

  have hmes_decomp' : ∀ i : Fin k', Lebesgue_measure (E' i) =
      ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0 := by
    intro i
    let atom'' : Fin (2^(k+k')) → Set (EuclideanSpace' d) := fun n =>
      if atomMembership k k' n (k + i) then atom E E' n else ∅
    have hE'_eq : E' i = ⋃ n, atom'' n := by
      rw [hE'_decomp i]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro ⟨n, hn, hx⟩
        use n
        simp only [atom'', hn, ite_true]
        exact hx
      · intro ⟨n, hx⟩
        simp only [atom''] at hx
        by_cases hn : atomMembership k k' n (k + i)
        · simp only [hn, ite_true] at hx
          exact ⟨n, hn, hx⟩
        · simp only [hn] at hx
          exact False.elim hx
    have hdisj'' : Set.univ.PairwiseDisjoint atom'' := by
      intro i₁ _ i₂ _ hi
      simp only [Function.onFun, atom'']
      by_cases h1 : atomMembership k k' i₁ (k + i) <;> by_cases h2 : atomMembership k k' i₂ (k + i)
      · simp only [h1, h2, ite_true]
        exact atom_pairwiseDisjoint E E' (by trivial : i₁ ∈ Set.univ) (by trivial) hi
      · simp only [h1, h2, ite_true]
        rw [Set.disjoint_left]; intro _ _; simp
      · simp only [h1, h2, ite_true]
        rw [Set.disjoint_left]; simp
      · simp only [h1, h2]
        rw [Set.disjoint_left]; simp
    have hmes''_atom : ∀ n, LebesgueMeasurable (atom'' n) := by
      intro n
      simp only [atom'']
      by_cases h : atomMembership k k' n (k + i)
      · simp only [h, ite_true]; exact hatom_mes n
      · simp only [h]; exact LebesgueMeasurable.empty
    calc Lebesgue_measure (E' i) = Lebesgue_measure (⋃ n, atom'' n) := by rw [hE'_eq]
      _ = ∑' n, Lebesgue_measure (atom'' n) := Lebesgue_measure.finite_union hmes''_atom hdisj''
      _ = ∑ n : Fin (2^(k+k')), Lebesgue_measure (atom'' n) := tsum_fintype _
      _ = ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0 := by
          congr 1; funext n; simp only [atom'']
          by_cases h : atomMembership k k' n (k + i)
          · simp only [h, ite_true]; rfl
          · simp only [h]; exact Lebesgue_measure.empty

  -- Step 7: Compute weightedMeasureSum using decomposition
  calc weightedMeasureSum c E
      = ∑ i : Fin k, (c i) * Lebesgue_measure (E i) := rfl
    _ = ∑ i : Fin k, (c i) * (∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0) := by
        congr 1; ext i; congr 1; exact hmes_decomp i
    _ = ∑ i : Fin k, ∑ n : Fin (2^(k+k')), (c i) * (if atomMembership k k' n i then atomMeas n else 0) := by
        congr 1; ext i
        -- c i * sum = sum of c i * each term
        have hf_nonneg : ∀ n : Fin (2^(k+k')), 0 ≤ (if atomMembership k k' n i then atomMeas n else 0) := by
          intro n
          split_ifs
          · exact Lebesgue_outer_measure.nonneg _
          · rfl
        exact EReal.mul_finset_sum_of_nonneg (2^(k+k')) (c i) (fun n => if atomMembership k k' n i then atomMeas n else 0) hf_nonneg
    _ = ∑ i : Fin k, ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then (c i) * atomMeas n else 0 := by
        congr 1; ext i; congr 1; ext n
        split_ifs <;> simp
    _ = ∑ n : Fin (2^(k+k')), ∑ i : Fin k, if atomMembership k k' n i then (c i) * atomMeas n else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k, if atomMembership k k' n i then c i else 0) := by
        congr 1; ext n
        -- Factoring: ∑ i, if p then c i * m else 0 = m * ∑ i, if p then c i else 0
        have hc_nonneg : ∀ i : Fin k, 0 ≤ (if atomMembership k k' n i then c i else 0) := fun i => by
          split_ifs; exact hnonneg i; rfl
        rw [EReal.mul_finset_sum_of_nonneg k (atomMeas n) _ hc_nonneg]
        congr 1; ext i
        split_ifs with h
        · -- c i * atomMeas n = atomMeas n * c i
          exact (EReal.mul_comm (atomMeas n) (c i)).symm
        · simp
    _ = ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k', if atomMembership k k' n (k + i) then c' i else 0) := by
        congr 1; ext n
        by_cases h : (atom E E' n).Nonempty
        · congr 1; exact hbit_eq n h
        · -- Empty atom has measure 0, so this term is 0
          rw [Set.not_nonempty_iff_eq_empty] at h
          have hzero : atomMeas n = 0 := by
            simp only [atomMeas, h, Lebesgue_measure.empty]
          simp only [hzero, zero_mul]
    _ = ∑ n : Fin (2^(k+k')), ∑ i : Fin k', if atomMembership k k' n (k + i) then (c' i) * atomMeas n else 0 := by
        congr 1; ext n
        -- Expanding: m * ∑ i, if p then c i else 0 = ∑ i, if p then c i * m else 0
        have hc'_nonneg : ∀ i : Fin k', 0 ≤ (if atomMembership k k' n (k + i) then c' i else 0) := fun i => by
          split_ifs; exact hnonneg' i; rfl
        rw [EReal.mul_finset_sum_of_nonneg k' (atomMeas n) _ hc'_nonneg]
        congr 1; ext i
        split_ifs with h
        · exact EReal.mul_comm (atomMeas n) (c' i)
        · simp
    _ = ∑ i : Fin k', ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then (c' i) * atomMeas n else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin k', (c' i) * (∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0) := by
        congr 1; ext i
        -- c' i * sum = sum of c' i * each term, then distribute through conditionals
        have hf_nonneg : ∀ n : Fin (2^(k+k')), 0 ≤ (if atomMembership k k' n (k + i) then atomMeas n else 0) := by
          intro n
          split_ifs
          · exact Lebesgue_outer_measure.nonneg _
          · rfl
        rw [EReal.mul_finset_sum_of_nonneg (2^(k+k')) (c' i) _ hf_nonneg]
        congr 1; ext n
        split_ifs <;> simp
    _ = ∑ i : Fin k', (c' i) * Lebesgue_measure (E' i) := by
        congr 1; ext i; congr 1; exact (hmes_decomp' i).symm
    _ = weightedMeasureSum c' E' := rfl

/-! ## Single-family atoms (k' = 0 specialization)

When working with a single family of sets (no second family to compare against),
we specialize the atom machinery with k' = 0. -/

/-- The atom for a single family of sets, using k' = 0 in the general atom definition -/
def singleAtom {X : Type*} {k : ℕ} (E : Fin k → Set X) (n : Fin (2^k)) : Set X :=
  atom E (fun _ : Fin 0 => ∅) ⟨n.val, by simp only [add_zero]; exact n.isLt⟩

/-- Single atoms are pairwise disjoint -/
lemma singleAtom_pairwiseDisjoint {X : Type*} {k : ℕ} (E : Fin k → Set X) :
    Set.univ.PairwiseDisjoint (singleAtom E) := by
  intro i _ j _ hij
  simp only [Function.onFun, singleAtom]
  have hlt_i : i.val < 2^(k+0) := by simp only [add_zero]; exact i.isLt
  have hlt_j : j.val < 2^(k+0) := by simp only [add_zero]; exact j.isLt
  have hij' : (⟨i.val, hlt_i⟩ : Fin (2^(k+0))) ≠ ⟨j.val, hlt_j⟩ := by
    intro h; apply hij; ext; exact Fin.mk.inj h
  exact atom_pairwiseDisjoint E (fun _ : Fin 0 => ∅) (by simp : i ∈ Set.univ) (by simp : j ∈ Set.univ) hij'

/-- Membership in singleAtom is determined by bit pattern -/
lemma mem_singleAtom_iff {X : Type*} {k : ℕ} (E : Fin k → Set X) (n : Fin (2^k)) (x : X) :
    x ∈ singleAtom E n ↔ ∀ i : Fin k, n.val.testBit i.val ↔ x ∈ E i := by
  simp only [singleAtom, atom, Set.mem_ofPred_eq]
  constructor
  · intro ⟨h1, _⟩ i
    specialize h1 i
    rw [atomMembership_eq_testBit] at h1
    convert h1 using 1
  · intro h
    constructor
    · intro i
      rw [atomMembership_eq_testBit]
      exact h i
    · intro i; exact Fin.elim0 i

/-- Every point is in exactly one singleAtom -/
lemma exists_unique_singleAtom {X : Type*} [DecidableEq X] {k : ℕ} (E : Fin k → Set X) (x : X) :
    ∃! n : Fin (2^k), x ∈ singleAtom E n := by
  let n : ℕ := atomIndexOf E (fun _ : Fin 0 => ∅) x
  have hn_lt : n < 2^k := by
    have := atomIndexOf_lt E (fun _ : Fin 0 => ∅) x
    simp only [add_zero] at this
    exact this
  use ⟨n, hn_lt⟩
  constructor
  · simp only
    rw [mem_singleAtom_iff]
    intro i
    exact atomIndexOf_testBit_E E (fun _ : Fin 0 => ∅) x i
  · intro m hm
    ext
    rw [mem_singleAtom_iff] at hm
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · have h1 := hm ⟨j, hj⟩
      have h2 := atomIndexOf_testBit_E E (fun _ : Fin 0 => ∅) x ⟨j, hj⟩
      by_cases hx : x ∈ E ⟨j, hj⟩
      · rw [h1.mpr hx, h2.mpr hx]
      · have hm_false : (m.val.testBit j) = false := Bool.eq_false_iff.mpr (fun ht => hx (h1.mp ht))
        have hn_false : (n.testBit j) = false := Bool.eq_false_iff.mpr (fun ht => hx (h2.mp ht))
        rw [hm_false, hn_false]
    · have hm_lt : m.val < 2^k := m.isLt
      have hn_lt' : (atomIndexOf E (fun _ : Fin 0 => ∅) x) < 2^k := hn_lt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (le_of_not_gt hj)))]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn_lt' (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (le_of_not_gt hj)))]

/-- The value on atom n is the sum of coefficients for sets containing that atom -/
noncomputable def atomValue {k : ℕ} (c : Fin k → ℝ) (n : Fin (2^k)) : ℝ :=
  ∑ i : Fin k, if n.val.testBit i.val then c i else 0

end UnsignedSimpleFunction.IntegralWellDef

/-- Lemma 1.3.4 (Well-definedness of simple integral) -/
lemma UnsignedSimpleFunction.integral_eq {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) {k:ℕ} {c: Fin k → EReal}
    {E: Fin k → Set (EuclideanSpace' d)} (hmes: ∀ i, LebesgueMeasurable (E i)) (hnonneg: ∀ i, c i ≥ 0)
    (heq: f = ∑ i, (c i) • (EReal.indicator (E i))) :
    hf.integ = ∑ i, (c i) * Lebesgue_measure (E i) := by
  -- Extract the canonical representation from hf
  -- hf gives: ∃ k', ∃ (c': Fin k' → EReal) (E': Fin k' → Set _), (∀ i, LebesgueMeasurable (E' i) ∧ c' i ≥ 0) ∧ f = ∑...
  -- hf.choose_spec.choose is c', hf.choose_spec.choose_spec.choose is E'
  let k' := hf.choose
  let c' := hf.choose_spec.choose
  let E' := hf.choose_spec.choose_spec.choose
  have hmes'_nonneg : ∀ i, LebesgueMeasurable (E' i) ∧ c' i ≥ 0 := hf.choose_spec.choose_spec.choose_spec.1
  have heq' : f = ∑ i, (c' i) • (EReal.indicator (E' i)) := hf.choose_spec.choose_spec.choose_spec.2

  -- The canonical representation also equals f
  have hfunc_eq : ∑ i, (c i) • (EReal.indicator (E i)) = ∑ i, (c' i) • (EReal.indicator (E' i)) := by
    rw [← heq, ← heq']

  -- Apply the core lemma: two representations of the same function give the same weighted measure
  have h := IntegralWellDef.weightedMeasureSum_eq_of_eq
    hmes (fun i => (hmes'_nonneg i).1) hnonneg (fun i => (hmes'_nonneg i).2) hfunc_eq

  -- h says: weightedMeasureSum c E = weightedMeasureSum c' E'
  -- Goal: ∑ i, (c' i) * Lebesgue_measure (E' i) = ∑ i, (c i) * Lebesgue_measure (E i)
  simp only [UnsignedSimpleFunction.IntegralWellDef.weightedMeasureSum] at h
  exact h.symm

/-- Definition 1.3.5 (almost always) -/
def AlmostAlways {d:ℕ} (P: EuclideanSpace' d → Prop) : Prop :=
  IsNull { x | ¬ P x }

/-- Definition 1.3.5 (almost everywhere equal) -/
def AlmostEverywhereEqual {d:ℕ} {X: Type*} (f g: EuclideanSpace' d → X) : Prop :=
  AlmostAlways (fun x ↦ f x = g x)

/-- Definition 1.3.5 (support) -/
def Support {X Y: Type*} [Zero Y] (f: X → Y) : Set X := { x | f x ≠ 0 }

lemma UnsignedSimpleFunction.support_measurable {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) : LebesgueMeasurable (Support f) := by
  -- Extract the representation: f = ∑ i, c(i) • EReal.indicator(E_i)
  obtain ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  -- Define E' i = E i if c i > 0, else ∅
  let E' : Fin k → Set (EuclideanSpace' d) := fun i => if c i > 0 then E i else ∅
  -- Each E' i is measurable
  have hE'_meas : ∀ i, LebesgueMeasurable (E' i) := fun i => by
    simp only [E']
    split_ifs with h
    · exact (hmes_nonneg i).1
    · exact LebesgueMeasurable.empty
  -- Key: Support f = ⋃ i, E' i
  have h_eq : Support f = ⋃ i, E' i := by
    ext x
    simp only [Support, Set.mem_ofPred_eq, Set.mem_iUnion, E']
    constructor
    · -- (⊆) If f(x) ≠ 0, some c_i > 0 and x ∈ E_i
      intro hne
      rw [heq] at hne
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hne
      -- Sum of nonneg terms is nonzero, so some term is nonzero
      have h_exists := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨i, _, hi_ne⟩ := h_exists
      use i
      -- c i * indicator ≠ 0 means c i > 0 and x ∈ E i
      by_cases hc : c i > 0
      · simp only [hc, ↓reduceIte]
        by_cases hx : x ∈ E i
        · exact hx
        · -- If x ∉ E i, then indicator is 0, so c i * 0 = 0, contradiction
          simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx,
                     EReal.coe_zero, mul_zero] at hi_ne
          exact absurd rfl hi_ne
      · -- c i ≤ 0, but c i ≥ 0, so c i = 0
        have hc_zero : c i = 0 := le_antisymm (le_of_not_gt hc) (hmes_nonneg i).2
        simp only [hc_zero, zero_mul] at hi_ne
        exact absurd rfl hi_ne
    · -- (⊇) If x ∈ E' i for some i, then f(x) ≠ 0
      intro ⟨i, hi⟩
      split_ifs at hi with hc
      · -- c i > 0 and x ∈ E i
        rw [heq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        -- f(x) ≥ c i * indicator(E i)(x) = c i > 0
        have h_term_pos : c i * EReal.indicator (E i) x > 0 := by
          simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem hi,
                     EReal.coe_one, mul_one]
          exact hc
        -- Sum of nonneg terms with one positive term is positive
        have h_sum_nonneg : ∀ j, 0 ≤ c j * EReal.indicator (E j) x := fun j =>
          mul_nonneg (hmes_nonneg j).2 (EReal.indicator_nonneg' (E j) x)
        have h_sum_pos : 0 < ∑ j : Fin k, c j * EReal.indicator (E j) x := by
          calc 0 < c i * EReal.indicator (E i) x := h_term_pos
            _ ≤ ∑ j : Fin k, c j * EReal.indicator (E j) x :=
                Finset.single_le_sum (fun j _ => h_sum_nonneg j) (Finset.mem_univ i)
        exact ne_of_gt h_sum_pos
      · -- hi : x ∈ ∅, contradiction
        exact absurd hi (Set.notMem_empty x)
  rw [h_eq]
  exact LebesgueMeasurable.finite_union hE'_meas

lemma AlmostAlways.ofAlways {d:ℕ} {P: EuclideanSpace' d → Prop} (h: ∀ x, P x) : AlmostAlways P := by
  -- AlmostAlways P means IsNull { x | ¬ P x }, i.e., Lebesgue_outer_measure { x | ¬ P x } = 0
  -- If ∀ x, P x, then { x | ¬ P x } = ∅
  unfold AlmostAlways IsNull
  have h_empty : { x | ¬ P x } = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact h x
  rw [h_empty]
  exact Lebesgue_outer_measure.of_empty d

lemma AlmostAlways.mp {d:ℕ} {P Q: EuclideanSpace' d → Prop} (hP: AlmostAlways P) (himp: ∀ x, P x → Q x) : AlmostAlways Q := by
  -- AlmostAlways P means IsNull { x | ¬ P x }, i.e., Lebesgue_outer_measure { x | ¬ P x } = 0
  -- If P → Q everywhere, then ¬Q → ¬P (contrapositive), so { x | ¬ Q x } ⊆ { x | ¬ P x }
  unfold AlmostAlways IsNull at *
  -- hP : Lebesgue_outer_measure { x | ¬ P x } = 0
  -- Goal: Lebesgue_outer_measure { x | ¬ Q x } = 0
  have h_subset : { x | ¬ Q x } ⊆ { x | ¬ P x } := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    exact fun hp => hx (himp x hp)
  -- By monotonicity: measure { x | ¬ Q x } ≤ measure { x | ¬ P x } = 0
  have h_le := Lebesgue_outer_measure.mono h_subset
  rw [hP] at h_le
  exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)

lemma AlmostAlways.countable {d:ℕ} {I: Type*} [Countable I] {P: I → EuclideanSpace' d → Prop} (hP: ∀ i, AlmostAlways (P i)) : AlmostAlways (fun x ↦ ∀ i, P i x) := by
  -- AlmostAlways (fun x ↦ ∀ i, P i x) means IsNull { x | ¬ ∀ i, P i x }
  -- { x | ¬ ∀ i, P i x } = { x | ∃ i, ¬ P i x } = ⋃ᵢ { x | ¬ P i x }
  -- Each { x | ¬ P i x } is null by hP, and a countable union of null sets is null
  unfold AlmostAlways IsNull at *
  -- Goal: Lebesgue_outer_measure { x | ¬ ∀ i, P i x } = 0
  -- hP i : Lebesgue_outer_measure { x | ¬ P i x } = 0
  have h_eq : { x | ¬ ∀ i, P i x } = ⋃ i, { x | ¬ P i x } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_forall]
  rw [h_eq]
  -- Need: Lebesgue_outer_measure (⋃ i, { x | ¬ P i x }) = 0
  -- Use countable type I via Encodable
  cases nonempty_encodable I with
  | intro enc =>
    -- Now have Encodable I, can use ℕ-indexed union
    -- Reindex via Encodable.encode
    let E' : ℕ → Set (EuclideanSpace' d) := fun n => match @Encodable.decode I enc n with
      | some i => { x | ¬ P i x }
      | none => ∅
    have h_subset : (⋃ i : I, { x | ¬ P i x }) ⊆ ⋃ n : ℕ, E' n := by
      intro x hx
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      use @Encodable.encode I enc i
      simp only [E', @Encodable.encodek I enc]
      exact hi
    have h_le := Lebesgue_outer_measure.mono h_subset
    have h_E'_null : ∀ n, Lebesgue_outer_measure (E' n) = 0 := fun n => by
      simp only [E']
      cases h : @Encodable.decode I enc n with
      | none => exact Lebesgue_outer_measure.of_empty d
      | some i => exact hP i
    -- By countable subadditivity: m(⋃ E'_n) ≤ ∑' n, m(E'_n) = ∑' n, 0 = 0
    have h_sum_zero : ∑' n, Lebesgue_outer_measure (E' n) = 0 := by
      simp only [h_E'_null, tsum_zero]
    have h_union_le := Lebesgue_outer_measure.union_le E'
    have h_bound : Lebesgue_outer_measure (⋃ i : I, { x | ¬ P i x }) ≤ 0 :=
      calc Lebesgue_outer_measure (⋃ i : I, { x | ¬ P i x })
          ≤ Lebesgue_outer_measure (⋃ n, E' n) := h_le
        _ ≤ ∑' n, Lebesgue_outer_measure (E' n) := h_union_le
        _ = 0 := h_sum_zero
    exact le_antisymm h_bound (Lebesgue_outer_measure.nonneg _)

/-- Almost everywhere equality is reflexive -/
lemma AlmostEverywhereEqual.refl {d:ℕ} {X: Type*} (f: EuclideanSpace' d → X) :
    AlmostEverywhereEqual f f :=
  -- {x | f x ≠ f x} = ∅, which is null
  AlmostAlways.ofAlways (fun _ => rfl)

/-- Almost everywhere equality is symmetric -/
lemma AlmostEverywhereEqual.symm {d:ℕ} {X: Type*} {f g: EuclideanSpace' d → X}
    (h: AlmostEverywhereEqual f g) : AlmostEverywhereEqual g f := by
  -- {x | g x ≠ f x} = {x | f x ≠ g x}, same set
  unfold AlmostEverywhereEqual AlmostAlways IsNull at *
  convert h using 2
  ext x
  exact ne_comm

/-- Almost everywhere equality is transitive -/
lemma AlmostEverywhereEqual.trans {d:ℕ} {X: Type*} {f g h: EuclideanSpace' d → X}
    (hfg: AlmostEverywhereEqual f g) (hgh: AlmostEverywhereEqual g h) :
    AlmostEverywhereEqual f h := by
  -- {x | f x ≠ h x} ⊆ {x | f x ≠ g x} ∪ {x | g x ≠ h x}
  -- Union of two null sets is null
  unfold AlmostEverywhereEqual AlmostAlways IsNull at *
  have h_subset : {x | f x ≠ h x} ⊆ {x | f x ≠ g x} ∪ {x | g x ≠ h x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    by_contra hc
    push Not at hc
    exact hx (hc.1.trans hc.2)
  -- Express union as ℕ-indexed union for countable subadditivity
  let E : ℕ → Set (EuclideanSpace' d) := fun n =>
    match n with
    | 0 => {x | f x ≠ g x}
    | 1 => {x | g x ≠ h x}
    | _ => ∅
  have h_union_eq : {x | f x ≠ g x} ∪ {x | g x ≠ h x} = ⋃ n, E n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, E]
    constructor
    · intro hx
      cases hx with
      | inl hl => exact ⟨0, hl⟩
      | inr hr => exact ⟨1, hr⟩
    · intro ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl hn
      | 1 => exact Or.inr hn
      | n + 2 => exact absurd hn (Set.notMem_empty x)
  have h_E_null : ∀ n, Lebesgue_outer_measure (E n) = 0 := fun n => by
    match n with
    | 0 => exact hfg
    | 1 => exact hgh
    | n + 2 => exact Lebesgue_outer_measure.of_empty d
  have h_sum_zero : ∑' n, Lebesgue_outer_measure (E n) = 0 := by simp only [h_E_null, tsum_zero]
  have h_union_le := Lebesgue_outer_measure.union_le E
  have h_bound : Lebesgue_outer_measure {x | f x ≠ h x} ≤ 0 :=
    calc Lebesgue_outer_measure {x | f x ≠ h x}
        ≤ Lebesgue_outer_measure (⋃ n, E n) := by rw [← h_union_eq]; exact Lebesgue_outer_measure.mono h_subset
      _ ≤ ∑' n, Lebesgue_outer_measure (E n) := h_union_le
      _ = 0 := h_sum_zero
  exact le_antisymm h_bound (Lebesgue_outer_measure.nonneg _)

/-- Almost everywhere equality is an equivalence relation -/
theorem AlmostEverywhereEqual.equivalence {d:ℕ} {X: Type*} :
    Equivalence (@AlmostEverywhereEqual d X) :=
  ⟨refl, symm, trans⟩

/-- Helper: sum of non-negative EReal values is nonnegative -/
private lemma EReal.finset_sum_nonneg {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg hf

/-- Helper: a finite sum of EReal values strictly less than ⊤ (and ≠ ⊥) is < ⊤ -/
private lemma EReal.finset_sum_lt_top {k : ℕ} {f : Fin k → EReal}
    (hf : ∀ i, f i < ⊤) : ∑ i : Fin k, f i < ⊤ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact EReal.add_lt_top (lt_top_iff_ne_top.mp (ih (fun i => hf i.castSucc)))
      (lt_top_iff_ne_top.mp (hf (Fin.last k)))

/-- Helper: if a finite sum of nonnegative EReal values equals ⊤, some term equals ⊤ -/
private lemma EReal.exists_eq_top_of_sum_eq_top {k : ℕ} {f : Fin k → EReal}
    (hsum : ∑ i : Fin k, f i = ⊤) : ∃ i, f i = ⊤ := by
  by_contra h
  push Not at h
  have hlt : ∀ i, f i < ⊤ := fun i => lt_top_iff_ne_top.mpr (h i)
  exact (ne_of_lt (EReal.finset_sum_lt_top hlt)) hsum

/-- Helper: weightedMeasureSum inequality when f ≤ g almost everywhere -/
private lemma UnsignedSimpleFunction.IntegralWellDef.weightedMeasureSum_le_of_aeLe
    {d k k' : ℕ}
    {c : Fin k → EReal} {E : Fin k → Set (EuclideanSpace' d)}
    {c' : Fin k' → EReal} {E' : Fin k' → Set (EuclideanSpace' d)}
    (hmes : ∀ i, LebesgueMeasurable (E i)) (hmes' : ∀ i, LebesgueMeasurable (E' i))
    (hnonneg : ∀ i, c i ≥ 0) (hnonneg' : ∀ i, c' i ≥ 0)
    (hae : AlmostAlways (fun x ↦ (∑ i, (c i) • (EReal.indicator (E i))) x ≤
                                 (∑ i, (c' i) • (EReal.indicator (E' i))) x)) :
    weightedMeasureSum c E ≤ weightedMeasureSum c' E' := by
  let atomMeas : Fin (2^(k+k')) → EReal := fun n => Lebesgue_measure (atom E E' n)
  have hatom_mes : ∀ n, LebesgueMeasurable (atom E E' n) := atom_measurable hmes hmes'
  let N : Set (EuclideanSpace' d) :=
    { x | ¬ ((∑ i, (c i) • (EReal.indicator (E i))) x ≤
             (∑ i, (c' i) • (EReal.indicator (E' i))) x) }
  have hN_null : Lebesgue_outer_measure N = 0 := hae
  have hmem_E : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n, ∀ i : Fin k,
      (x ∈ E i) ↔ atomMembership k k' n i := fun _ _ hx i => (hx.1 i).symm
  have hmem_E' : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n, ∀ i : Fin k',
      (x ∈ E' i) ↔ atomMembership k k' n (k + i) := fun _ _ hx i => (hx.2 i).symm
  have hsum_simp : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n,
      ∑ i : Fin k, (c i) * (EReal.indicator (E i) x) =
      ∑ i : Fin k, if atomMembership k k' n i then c i else 0 := by
    intro n x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : atomMembership k k' n i
    · simp only [h]
      exact indicator_mul_mem (E i) (c i) x ((hmem_E n x hx i).mpr h)
    · simp only [h]
      exact indicator_mul_not_mem (E i) (c i) x (fun hc => h ((hmem_E n x hx i).mp hc))
  have hsum_simp' : ∀ n : Fin (2^(k+k')), ∀ x ∈ atom E E' n,
      ∑ i : Fin k', (c' i) * (EReal.indicator (E' i) x) =
      ∑ i : Fin k', if atomMembership k k' n (k + i) then c' i else 0 := by
    intro n x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : atomMembership k k' n (k + i)
    · simp only [h]
      exact indicator_mul_mem (E' i) (c' i) x ((hmem_E' n x hx i).mpr h)
    · simp only [h]
      exact indicator_mul_not_mem (E' i) (c' i) x (fun hc => h ((hmem_E' n x hx i).mp hc))
  have hbit_le : ∀ n : Fin (2^(k+k')), (∃ x ∈ atom E E' n, x ∉ N) →
      (∑ i : Fin k, if atomMembership k k' n i = true then c i else 0 : EReal) ≤
      (∑ i : Fin k', if atomMembership k k' n (k + i) = true then c' i else 0 : EReal) := by
    intro n ⟨x, hx_atom, hx_notN⟩
    have hle : (∑ i, (c i) • (EReal.indicator (E i))) x ≤
               (∑ i, (c' i) • (EReal.indicator (E' i))) x := by
      simpa [N] using hx_notN
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hle
    rw [hsum_simp n x hx_atom, hsum_simp' n x hx_atom] at hle
    exact hle
  have hmes_decomp : ∀ i : Fin k, Lebesgue_measure (E i) =
      ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0 := by
    intro i
    let atom' : Fin (2^(k+k')) → Set (EuclideanSpace' d) := fun n =>
      if atomMembership k k' n i then atom E E' n else ∅
    have hE_eq : E i = ⋃ n, atom' n := by
      rw [set_eq_biUnion_atoms E E' i]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro ⟨n, hn, hx⟩; exact ⟨n, by simp only [atom', hn, ite_true]; exact hx⟩
      · intro ⟨n, hx⟩
        simp only [atom'] at hx
        by_cases hn : atomMembership k k' n i
        · simp only [hn, ite_true] at hx; exact ⟨n, hn, hx⟩
        · simp only [hn] at hx; exact False.elim hx
    have hdisj' : Set.univ.PairwiseDisjoint atom' := by
      intro i₁ _ i₂ _ hi
      simp only [Function.onFun, atom']
      by_cases h1 : atomMembership k k' i₁ i <;> by_cases h2 : atomMembership k k' i₂ i
      · simp only [h1, h2, ite_true]
        exact atom_pairwiseDisjoint E E' (by trivial) (by trivial) hi
      · simp only [h1, h2, ite_true]; rw [Set.disjoint_left]; intro _ _; simp
      · simp only [h1, h2, ite_true]; rw [Set.disjoint_left]; simp
      · simp only [h1, h2]; rw [Set.disjoint_left]; simp
    have hmes'_atom : ∀ n, LebesgueMeasurable (atom' n) := fun n => by
      simp only [atom']
      split_ifs
      · exact hatom_mes n
      · exact LebesgueMeasurable.empty
    calc Lebesgue_measure (E i) = Lebesgue_measure (⋃ n, atom' n) := by rw [hE_eq]
      _ = ∑' n, Lebesgue_measure (atom' n) := Lebesgue_measure.finite_union hmes'_atom hdisj'
      _ = ∑ n : Fin (2^(k+k')), Lebesgue_measure (atom' n) := tsum_fintype _
      _ = ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0 := by
          congr 1; funext n; simp only [atom']
          split_ifs
          · rfl
          · exact Lebesgue_measure.empty
  have hmes_decomp' : ∀ i : Fin k', Lebesgue_measure (E' i) =
      ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0 := by
    intro i
    let atom'' : Fin (2^(k+k')) → Set (EuclideanSpace' d) := fun n =>
      if atomMembership k k' n (k + i) then atom E E' n else ∅
    have hE'_eq : E' i = ⋃ n, atom'' n := by
      rw [set_eq_biUnion_atoms' E E' i]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro ⟨n, hn, hx⟩; exact ⟨n, by simp only [atom'', hn, ite_true]; exact hx⟩
      · intro ⟨n, hx⟩
        simp only [atom''] at hx
        by_cases hn : atomMembership k k' n (k + i)
        · simp only [hn, ite_true] at hx; exact ⟨n, hn, hx⟩
        · simp only [hn] at hx; exact False.elim hx
    have hdisj'' : Set.univ.PairwiseDisjoint atom'' := by
      intro i₁ _ i₂ _ hi
      simp only [Function.onFun, atom'']
      by_cases h1 : atomMembership k k' i₁ (k + i) <;> by_cases h2 : atomMembership k k' i₂ (k + i)
      · simp only [h1, h2, ite_true]
        exact atom_pairwiseDisjoint E E' (by trivial) (by trivial) hi
      · simp only [h1, h2, ite_true]; rw [Set.disjoint_left]; intro _ _; simp
      · simp only [h1, h2, ite_true]; rw [Set.disjoint_left]; simp
      · simp only [h1, h2]; rw [Set.disjoint_left]; simp
    have hmes''_atom : ∀ n, LebesgueMeasurable (atom'' n) := fun n => by
      simp only [atom'']
      split_ifs
      · exact hatom_mes n
      · exact LebesgueMeasurable.empty
    calc Lebesgue_measure (E' i) = Lebesgue_measure (⋃ n, atom'' n) := by rw [hE'_eq]
      _ = ∑' n, Lebesgue_measure (atom'' n) := Lebesgue_measure.finite_union hmes''_atom hdisj''
      _ = ∑ n : Fin (2^(k+k')), Lebesgue_measure (atom'' n) := tsum_fintype _
      _ = ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0 := by
          congr 1; funext n; simp only [atom'']
          split_ifs
          · rfl
          · exact Lebesgue_measure.empty
  have hlhs : weightedMeasureSum c E =
      ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k, if atomMembership k k' n i then c i else 0) := by
    calc weightedMeasureSum c E
        = ∑ i : Fin k, (c i) * (∑ n : Fin (2^(k+k')), if atomMembership k k' n i then atomMeas n else 0) := by
            unfold weightedMeasureSum
            congr 1; ext i; congr 1; exact hmes_decomp i
      _ = ∑ i : Fin k, ∑ n : Fin (2^(k+k')), if atomMembership k k' n i then (c i) * atomMeas n else 0 := by
            congr 1; ext i
            have hf_nn : ∀ n : Fin (2^(k+k')), 0 ≤ (if atomMembership k k' n i then atomMeas n else 0) := fun n => by
              split_ifs; exact Lebesgue_outer_measure.nonneg _; rfl
            rw [EReal.mul_finset_sum_of_nonneg (2^(k+k')) (c i) _ hf_nn]
            congr 1; ext n; split_ifs <;> simp
      _ = ∑ n : Fin (2^(k+k')), ∑ i : Fin k, if atomMembership k k' n i then (c i) * atomMeas n else 0 :=
            Finset.sum_comm
      _ = ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k, if atomMembership k k' n i then c i else 0) := by
            congr 1; ext n
            have hc_nn : ∀ i : Fin k, 0 ≤ (if atomMembership k k' n i then c i else 0) := fun i => by
              split_ifs; exact hnonneg i; rfl
            rw [EReal.mul_finset_sum_of_nonneg k (atomMeas n) _ hc_nn]
            congr 1; ext i; split_ifs
            · exact (EReal.mul_comm (atomMeas n) (c i)).symm
            · simp
  have hrhs : weightedMeasureSum c' E' =
      ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k', if atomMembership k k' n (k + i) then c' i else 0) := by
    calc weightedMeasureSum c' E'
        = ∑ i : Fin k', (c' i) * (∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then atomMeas n else 0) := by
            unfold weightedMeasureSum
            congr 1; ext i; congr 1; exact hmes_decomp' i
      _ = ∑ i : Fin k', ∑ n : Fin (2^(k+k')), if atomMembership k k' n (k + i) then (c' i) * atomMeas n else 0 := by
            congr 1; ext i
            have hf_nn : ∀ n : Fin (2^(k+k')), 0 ≤ (if atomMembership k k' n (k + i) then atomMeas n else 0) := fun n => by
              split_ifs; exact Lebesgue_outer_measure.nonneg _; rfl
            rw [EReal.mul_finset_sum_of_nonneg (2^(k+k')) (c' i) _ hf_nn]
            congr 1; ext n; split_ifs <;> simp
      _ = ∑ n : Fin (2^(k+k')), ∑ i : Fin k', if atomMembership k k' n (k + i) then (c' i) * atomMeas n else 0 :=
            Finset.sum_comm
      _ = ∑ n : Fin (2^(k+k')), atomMeas n * (∑ i : Fin k', if atomMembership k k' n (k + i) then c' i else 0) := by
            congr 1; ext n
            have hc'_nn : ∀ i : Fin k', 0 ≤ (if atomMembership k k' n (k + i) then c' i else 0) := fun i => by
              split_ifs; exact hnonneg' i; rfl
            rw [EReal.mul_finset_sum_of_nonneg k' (atomMeas n) _ hc'_nn]
            congr 1; ext i; split_ifs
            · exact (EReal.mul_comm (atomMeas n) (c' i)).symm
            · simp
  rw [hlhs, hrhs]
  apply Finset.sum_le_sum
  intro n _
  by_cases h_wit : ∃ x ∈ atom E E' n, x ∉ N
  · exact mul_le_mul_of_nonneg_left (hbit_le n h_wit) (Lebesgue_outer_measure.nonneg _)
  · push Not at h_wit
    have hsub : atom E E' n ⊆ N := fun x hx => by
      by_contra hnot
      exact h_wit x hx (by simpa [N] using hnot)
    have hle_zero : atomMeas n ≤ 0 := by
      calc atomMeas n = Lebesgue_outer_measure (atom E E' n) := rfl
        _ ≤ Lebesgue_outer_measure N := Lebesgue_outer_measure.mono hsub
        _ = 0 := hN_null
    have hzero : atomMeas n = 0 := le_antisymm hle_zero (Lebesgue_outer_measure.nonneg _)
    simp only [hzero, zero_mul, le_refl]

/-- Exercise 1.3.1 (i) (Unsigned linearity, sum) -/
lemma UnsignedSimpleFunction.integral_add {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) (hg: UnsignedSimpleFunction g) :
  (hf.add hg).integ = hf.integ + hg.integ := by
  -- [Exercise solution]
  have ⟨k₁, c₁, E₁, ⟨hmes₁, heq₁⟩⟩ := hf
  have ⟨k₂, c₂, E₂, ⟨hmes₂, heq₂⟩⟩ := hg
  let c : Fin (k₁ + k₂) → EReal := fun i => if h : i < k₁ then c₁ ⟨i, h⟩ else c₂ ⟨i - k₁, by omega⟩
  let E : Fin (k₁ + k₂) → Set (EuclideanSpace' d) := fun i => if h : i < k₁ then E₁ ⟨i, h⟩ else E₂ ⟨i - k₁, by omega⟩
  have hmes : ∀ i, LebesgueMeasurable (E i) := fun i => by
    dsimp [E]
    split_ifs with h
    · exact (hmes₁ ⟨i, h⟩).1
    · exact (hmes₂ ⟨i - k₁, by omega⟩).1
  have hnonneg : ∀ i, c i ≥ 0 := fun i => by
    dsimp [c]
    split_ifs with h
    · exact (hmes₁ ⟨i, h⟩).2
    · exact (hmes₂ ⟨i - k₁, by omega⟩).2
  have heq : f + g = ∑ i, (c i) • (EReal.indicator (E i)) := by
    ext x
    rw [heq₁, heq₂]
    simp [c, E, Fin.sum_univ_add]
  have h_add := (hf.add hg).integral_eq hmes hnonneg heq
  have h_f := hf.integral_eq (fun i => (hmes₁ i).1) (fun i => (hmes₁ i).2) heq₁
  have h_g := hg.integral_eq (fun i => (hmes₂ i).1) (fun i => (hmes₂ i).2) heq₂
  rw [h_add, h_f, h_g]
  simp only [c, E, Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · simp [i.isLt]
  · have hnot : ¬ (k₁ + (i : ℕ) < k₁) := by omega
    simp [hnot]

/-- Exercise 1.3.1 (i) (Unsigned linearity, scalar multiple) -/
lemma UnsignedSimpleFunction.integral_smul {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) {c:EReal} (hc: c ≥ 0) :
  (hf.smul hc).integ = c * hf.integ := by
  -- [Exercise solution]
  have ⟨k, c', E, ⟨hmes, heq⟩⟩ := hf
  have hmes' : ∀ i, LebesgueMeasurable (E i) := fun i => (hmes i).1
  have hnonneg' : ∀ i, c * c' i ≥ 0 := fun i => mul_nonneg hc (hmes i).2
  have heq' : c • f = ∑ i, (c * c' i) • EReal.indicator (E i) := by
    rw [heq]
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [EReal.mul_finset_sum_of_nonneg k c (fun i => (c' i) * EReal.indicator (E i) x)
        (fun i => mul_nonneg (hmes i).2 (EReal.indicator_nonneg' (E i) x))]
    congr 1; ext i; rw [mul_assoc]
  have h_smul := (hf.smul hc).integral_eq hmes' hnonneg' heq'
  have h_f := hf.integral_eq hmes' (fun i => (hmes i).2) heq
  rw [h_smul, h_f]
  have hterm_nn : ∀ i, 0 ≤ c' i * Lebesgue_measure (E i) := fun i =>
    mul_nonneg (hmes i).2 (Lebesgue_outer_measure.nonneg _)
  rw [EReal.mul_finset_sum_of_nonneg k c _ hterm_nn]
  congr 1; ext i; rw [mul_assoc]

/-- Exercise 1.3.1 (ii) (Finiteness) -/
lemma UnsignedSimpleFunction.integral_finite_iff {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) :
  (hf.integ < ⊤) ↔ (AlmostAlways (fun x ↦ f x < ⊤)) ∧ (Lebesgue_measure (Support f)) < ⊤ := by
  -- [Exercise solution]
  have ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  have h_integ := hf.integral_eq (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg i).2) heq
  have hterm_nn : ∀ i, 0 ≤ c i * Lebesgue_measure (E i) := fun i =>
    mul_nonneg (hmes_nonneg i).2 (Lebesgue_outer_measure.nonneg _)
  constructor
  · intro hlt
    rw [h_integ] at hlt
    have hterm_lt : ∀ i, c i * Lebesgue_measure (E i) < ⊤ := fun i => by
      have hle : c i * Lebesgue_measure (E i) ≤ ∑ j : Fin k, c j * Lebesgue_measure (E j) :=
        Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
      exact lt_of_le_of_lt hle hlt
    constructor
    · -- AlmostAlways (fun x ↦ f x < ⊤)
      let E_top : Fin k → Set (EuclideanSpace' d) := fun i => if c i = ⊤ then E i else ∅
      have hsub : { x | ¬ (f x < ⊤) } ⊆ ⋃ i, E_top i := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hx
        rw [heq] at hx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
        obtain ⟨i, hi_top⟩ := EReal.exists_eq_top_of_sum_eq_top hx
        simp only [Set.mem_iUnion, E_top]
        refine ⟨i, ?_⟩
        by_cases hci : c i = ⊤
        · simp only [hci, ↓reduceIte]
          by_contra hx_not
          simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx_not,
            EReal.coe_zero, mul_zero] at hi_top
          exact EReal.zero_ne_top hi_top
        · exfalso
          by_cases hx_in : x ∈ E i
          · simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem hx_in,
              EReal.coe_one, mul_one] at hi_top
            exact hci hi_top
          · simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx_in,
              EReal.coe_zero, mul_zero] at hi_top
            exact EReal.zero_ne_top hi_top
      have h_top_zero : ∀ i, Lebesgue_outer_measure (E_top i) = 0 := fun i => by
        dsimp [E_top]
        split_ifs with hci
        · have hterm := hterm_lt i
          rw [hci] at hterm
          by_contra hm
          have hm_pos : 0 < Lebesgue_measure (E i) :=
            lt_of_le_of_ne (Lebesgue_outer_measure.nonneg _) (Ne.symm hm)
          rw [EReal.top_mul_of_pos hm_pos] at hterm
          exact lt_irrefl ⊤ hterm
        · exact Lebesgue_outer_measure.of_empty d
      unfold AlmostAlways IsNull
      have hle := calc Lebesgue_outer_measure { x | ¬ (f x < ⊤) }
          ≤ Lebesgue_outer_measure (⋃ i, E_top i) := Lebesgue_outer_measure.mono hsub
        _ ≤ ∑ i : Fin k, Lebesgue_outer_measure (E_top i) := Lebesgue_outer_measure.finite_union_le E_top
        _ = 0 := by simp [h_top_zero]
      exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
    · -- Lebesgue_measure (Support f) < ⊤
      let E_pos : Fin k → Set (EuclideanSpace' d) := fun i => if 0 < c i then E i else ∅
      have hsub : Support f ⊆ ⋃ i, E_pos i := by
        intro x hx
        simp only [Support, Set.mem_ofPred_eq] at hx
        rw [heq] at hx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
        obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        simp only [Set.mem_iUnion, E_pos]
        refine ⟨i, ?_⟩
        by_cases hci : 0 < c i
        · simp only [hci, ↓reduceIte]
          by_contra hx_not
          simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx_not,
            EReal.coe_zero, mul_zero] at hi_ne
          exact hi_ne rfl
        · have hci_zero : c i = 0 := le_antisymm (le_of_not_gt hci) (hmes_nonneg i).2
          simp only [hci_zero, zero_mul] at hi_ne
          exact absurd rfl hi_ne
      have h_pos_lt : ∀ i, Lebesgue_outer_measure (E_pos i) < ⊤ := fun i => by
        dsimp [E_pos]
        split_ifs with hci
        · have hterm := hterm_lt i
          by_contra hm_not
          have hm_top : Lebesgue_measure (E i) = ⊤ := top_le_iff.mp (le_of_not_gt hm_not)
          rw [hm_top, EReal.mul_top_of_pos hci] at hterm
          exact lt_irrefl ⊤ hterm
        · rw [Lebesgue_outer_measure.of_empty d]; exact EReal.zero_lt_top
      calc Lebesgue_measure (Support f)
          ≤ Lebesgue_outer_measure (⋃ i, E_pos i) := Lebesgue_outer_measure.mono hsub
        _ ≤ ∑ i : Fin k, Lebesgue_outer_measure (E_pos i) := Lebesgue_outer_measure.finite_union_le E_pos
        _ < ⊤ := EReal.finset_sum_lt_top h_pos_lt
  · intro ⟨hae_top, hsupp_fin⟩
    rw [h_integ]
    apply EReal.finset_sum_lt_top
    intro i
    by_cases hci_zero : c i = 0
    · simp only [hci_zero, zero_mul]; exact EReal.zero_lt_top
    · have hci_pos : 0 < c i := lt_of_le_of_ne (hmes_nonneg i).2 (Ne.symm hci_zero)
      by_cases hci_top : c i = ⊤
      · -- E i ⊆ { x | ¬ (f x < ⊤) }, which is null
        have hsub : E i ⊆ { x | ¬ (f x < ⊤) } := by
          intro x hx
          simp only [Set.mem_ofPred_eq, not_lt, top_le_iff]
          rw [heq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hterm_top : c i * EReal.indicator (E i) x = ⊤ := by
            rw [hci_top, EReal.indicator_of_mem hx, mul_one]
          have hterm_le : c i * EReal.indicator (E i) x ≤ ∑ j : Fin k, c j * EReal.indicator (E j) x :=
            Finset.single_le_sum (fun j _ => mul_nonneg (hmes_nonneg j).2 (EReal.indicator_nonneg' (E j) x)) (Finset.mem_univ i)
          rw [hterm_top] at hterm_le
          exact top_le_iff.mp hterm_le
        have hm_le : Lebesgue_measure (E i) ≤ 0 := by
          calc Lebesgue_measure (E i)
              ≤ Lebesgue_outer_measure { x | ¬ (f x < ⊤) } := Lebesgue_outer_measure.mono hsub
            _ = 0 := hae_top
        have hm_zero : Lebesgue_measure (E i) = 0 := le_antisymm hm_le (Lebesgue_outer_measure.nonneg _)
        simp only [hm_zero, mul_zero]; exact EReal.zero_lt_top
      · -- 0 < c i < ⊤ and E i ⊆ Support f
        have hsub : E i ⊆ Support f := by
          intro x hx
          simp only [Support, Set.mem_ofPred_eq]
          rw [heq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hterm_pos : 0 < c i * EReal.indicator (E i) x := by
            rw [EReal.indicator_of_mem hx, mul_one]; exact hci_pos
          have hterm_le : c i * EReal.indicator (E i) x ≤ ∑ j : Fin k, c j * EReal.indicator (E j) x :=
            Finset.single_le_sum (fun j _ => mul_nonneg (hmes_nonneg j).2 (EReal.indicator_nonneg' (E j) x)) (Finset.mem_univ i)
          exact ne_of_gt (lt_of_lt_of_le hterm_pos hterm_le)
        have hm_lt : Lebesgue_measure (E i) < ⊤ :=
          lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hsupp_fin
        have hci_bot : c i ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero hci_pos)
        have hm_bot : Lebesgue_measure (E i) ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
        rw [← EReal.coe_toReal hci_top hci_bot, ← EReal.coe_toReal (ne_of_lt hm_lt) hm_bot, ← EReal.coe_mul]
        exact EReal.coe_lt_top _

/-- Exercise 1.3.1 (iii) (Vanishing) -/
lemma UnsignedSimpleFunction.integral_eq_zero_iff {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) :
  (hf.integ = 0) ↔ AlmostAlways (fun x ↦ f x = 0) := by
  -- [Exercise solution]
  have ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  have h_integ := hf.integral_eq (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg i).2) heq
  have hterm_nn : ∀ i, 0 ≤ c i * Lebesgue_measure (E i) := fun i =>
    mul_nonneg (hmes_nonneg i).2 (Lebesgue_outer_measure.nonneg _)
  constructor
  · intro hzero
    rw [h_integ] at hzero
    have hterm_zero : ∀ i, c i * Lebesgue_measure (E i) = 0 := fun i => by
      have hle : c i * Lebesgue_measure (E i) ≤ ∑ j : Fin k, c j * Lebesgue_measure (E j) :=
        Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
      rw [hzero] at hle
      exact le_antisymm hle (hterm_nn i)
    let E_pos : Fin k → Set (EuclideanSpace' d) := fun i => if c i = 0 then ∅ else E i
    have hsub : { x | ¬ (f x = 0) } ⊆ ⋃ i, E_pos i := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      rw [heq] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
      obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      simp only [Set.mem_iUnion, E_pos]
      refine ⟨i, ?_⟩
      by_cases hci : c i = 0
      · simp only [hci, zero_mul] at hi_ne; exact absurd rfl hi_ne
      · simp only [hci, ↓reduceIte]
        by_contra hx_not
        simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx_not,
          EReal.coe_zero, mul_zero] at hi_ne
        exact hi_ne rfl
    have h_pos_zero : ∀ i, Lebesgue_outer_measure (E_pos i) = 0 := fun i => by
      dsimp [E_pos]
      split_ifs with hci
      · exact Lebesgue_outer_measure.of_empty d
      · have hprod := hterm_zero i
        rcases mul_eq_zero.mp hprod with hc0 | hm0
        · exact absurd hc0 hci
        · exact hm0
    unfold AlmostAlways IsNull
    have hle := calc Lebesgue_outer_measure { x | ¬ (f x = 0) }
        ≤ Lebesgue_outer_measure (⋃ i, E_pos i) := Lebesgue_outer_measure.mono hsub
      _ ≤ ∑ i : Fin k, Lebesgue_outer_measure (E_pos i) := Lebesgue_outer_measure.finite_union_le E_pos
      _ = 0 := by simp [h_pos_zero]
    exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
  · intro hae
    rw [h_integ]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hci : c i = 0
    · simp [hci]
    · have hci_pos : 0 < c i := lt_of_le_of_ne (hmes_nonneg i).2 (Ne.symm hci)
      have hsub : E i ⊆ { x | ¬ (f x = 0) } := by
        intro x hx
        simp only [Set.mem_ofPred_eq]
        rw [heq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hterm_pos : 0 < c i * EReal.indicator (E i) x := by
          rw [EReal.indicator_of_mem hx, mul_one]; exact hci_pos
        have hterm_le : c i * EReal.indicator (E i) x ≤ ∑ j : Fin k, c j * EReal.indicator (E j) x :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hmes_nonneg j).2 (EReal.indicator_nonneg' (E j) x)) (Finset.mem_univ i)
        exact ne_of_gt (lt_of_lt_of_le hterm_pos hterm_le)
      have hm_le : Lebesgue_measure (E i) ≤ 0 := by
        calc Lebesgue_measure (E i)
            ≤ Lebesgue_outer_measure { x | ¬ (f x = 0) } := Lebesgue_outer_measure.mono hsub
          _ = 0 := hae
      have hm_zero : Lebesgue_measure (E i) = 0 := le_antisymm hm_le (Lebesgue_outer_measure.nonneg _)
      simp [hm_zero]

/-- Exercise 1.3.1 (iv) (Equivalence) -/
lemma UnsignedSimpleFunction.integral_eq_integral_of_aeEqual {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) (hg: UnsignedSimpleFunction g)
  (hae: AlmostEverywhereEqual f g) :
  hf.integ = hg.integ := by
  -- [Exercise solution]
  have ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  have ⟨k', c', E', hmes_nonneg', heq'⟩ := hg
  have h_f := hf.integral_eq (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg i).2) heq
  have h_g := hg.integral_eq (fun i => (hmes_nonneg' i).1) (fun i => (hmes_nonneg' i).2) heq'
  rw [h_f, h_g]
  apply le_antisymm
  · apply IntegralWellDef.weightedMeasureSum_le_of_aeLe
      (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg' i).1)
      (fun i => (hmes_nonneg i).2) (fun i => (hmes_nonneg' i).2)
    rw [← heq, ← heq']
    exact hae.mp (fun x h => le_of_eq h)
  · apply IntegralWellDef.weightedMeasureSum_le_of_aeLe
      (fun i => (hmes_nonneg' i).1) (fun i => (hmes_nonneg i).1)
      (fun i => (hmes_nonneg' i).2) (fun i => (hmes_nonneg i).2)
    rw [← heq, ← heq']
    exact hae.mp (fun x h => le_of_eq h.symm)

/-- Exercise 1.3.1 (v) (Monotonicity) -/
lemma UnsignedSimpleFunction.integral_le_integral_of_aeLe {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) (hg: UnsignedSimpleFunction g)
  (hae: AlmostAlways (fun x ↦ f x ≤ g x)) :
  hf.integ ≤ hg.integ := by
  -- [Exercise solution]
  have ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  have ⟨k', c', E', hmes_nonneg', heq'⟩ := hg
  have h_f := hf.integral_eq (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg i).2) heq
  have h_g := hg.integral_eq (fun i => (hmes_nonneg' i).1) (fun i => (hmes_nonneg' i).2) heq'
  rw [h_f, h_g]
  apply IntegralWellDef.weightedMeasureSum_le_of_aeLe
    (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg' i).1)
    (fun i => (hmes_nonneg i).2) (fun i => (hmes_nonneg' i).2)
  rw [← heq, ← heq']
  exact hae

/-- Exercise 1.3.1(vi) (Compatibility with Lebesgue measure, indicator) -/
lemma UnsignedSimpleFunction.indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
  UnsignedSimpleFunction (Real.toEReal ∘ E.indicator') := by
  use 1, fun _ => (1 : EReal), fun _ => E
  constructor
  · intro
    exact ⟨hE, zero_le_one⟩
  · ext x
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_one]
    simp [EReal.indicator, Real.EReal_fun]

/-- Exercise 1.3.1(vi) (Compatibility with Lebesgue measure, integral of an indicator) -/
lemma UnsignedSimpleFunction.integral_indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
  (UnsignedSimpleFunction.indicator hE).integ = Lebesgue_measure E := by
  have hrep : Real.toEReal ∘ E.indicator' =
      ∑ i : Fin 1, (1 : EReal) • EReal.indicator ((fun _ : Fin 1 => E) i) := by
    ext x
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_one]
    simp [EReal.indicator, Real.EReal_fun]
  have h := integral_eq (indicator hE) (fun _ => hE) (fun _ => zero_le_one) hrep
  simpa [Fin.sum_univ_one] using h

private lemma SimpleFunction.abs_of_sum_indicator {d k : ℕ} {Y : Type*} [RCLike Y]
    {f : EuclideanSpace' d → Y} {c : Fin k → Y} {E : Fin k → Set (EuclideanSpace' d)}
    (hmes : ∀ i, LebesgueMeasurable (E i))
    (heq : ∀ x, f x = ∑ i : Fin k, c i * algebraMap ℝ Y ((E i).indicator' x)) :
    UnsignedSimpleFunction (EReal.abs_fun f) := by
  classical
  open UnsignedSimpleFunction.IntegralWellDef in
  let c_atom : Fin (2^k) → EReal := fun n =>
    ‖∑ i : Fin k, if n.val.testBit i.val then c i else 0‖.toEReal
  let A : Fin (2^k) → Set (EuclideanSpace' d) := singleAtom E
  use 2^k, c_atom, A
  constructor
  · intro n
    constructor
    · simp only [A, singleAtom]
      exact atom_measurable hmes (fun i => Fin.elim0 i) ⟨n.val, by simp only [add_zero]; exact n.isLt⟩
    · exact EReal.coe_nonneg.mpr (norm_nonneg _)
  · ext x
    simp only [EReal.abs_fun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨n, hn_mem, hn_unique⟩ := exists_unique_singleAtom E x
    have hf_val : f x = ∑ i : Fin k, if n.val.testBit i.val then c i else 0 := by
      rw [heq x]
      apply Finset.sum_congr rfl
      intro i _
      rw [mem_singleAtom_iff] at hn_mem
      by_cases hbit : n.val.testBit i.val = true
      · simp only [hbit, ↓reduceIte, Set.indicator'_of_mem ((hn_mem i).mp hbit), map_one, mul_one]
      · have hx_out : x ∉ E i := fun h => hbit ((hn_mem i).mpr h)
        simp only [hbit, Bool.false_eq_true, ↓reduceIte, Set.indicator'_of_notMem hx_out, map_zero, mul_zero]
    have hrhs : (∑ m : Fin (2^k), c_atom m * EReal.indicator (A m) x) = c_atom n := by
      rw [Finset.sum_eq_single n]
      · simp only [A, EReal.indicator_of_mem hn_mem, mul_one]
      · intro m _ hm_ne
        have hx_notin : x ∉ A m := fun h => hm_ne (hn_unique m h)
        simp only [EReal.indicator_of_notMem hx_notin, mul_zero]
      · intro h; exact absurd (Finset.mem_univ n) h
    rw [hrhs, hf_val]

lemma RealSimpleFunction.abs {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : UnsignedSimpleFunction (EReal.abs_fun f) := by
  -- [Exercise solution]
  obtain ⟨k, c, E, hmes, heq⟩ := hf
  apply SimpleFunction.abs_of_sum_indicator hmes (c := c)
  intro x
  rw [heq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma ComplexSimpleFunction.abs {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : UnsignedSimpleFunction (EReal.abs_fun f) := by
  -- [Exercise solution]
  obtain ⟨k, c, E, hmes, heq⟩ := hf
  apply SimpleFunction.abs_of_sum_indicator hmes (c := c)
  intro x
  rw [heq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.indicator, Real.complex_fun]
  rfl

/-- Definition 1.3.6 (Absolutely convergent simple integral, real) -/
def RealSimpleFunction.AbsolutelyIntegrable {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : Prop :=
  (hf.abs).integ < ⊤

/-- Definition 1.3.6 (Absolutely convergent simple integral, complex) -/
def ComplexSimpleFunction.AbsolutelyIntegrable {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : Prop :=
  (hf.abs).integ < ⊤

/-! ## Disjoint representation for {name}`RealSimpleFunction`

Measure-theory specific lemmas for the disjoint representation of simple functions. -/

namespace RealSimpleFunction.DisjointRepr

open UnsignedSimpleFunction.IntegralWellDef

/-- Single atoms are measurable -/
lemma singleAtom_measurable {d k : ℕ} {E : Fin k → Set (EuclideanSpace' d)}
    (hE : ∀ i, LebesgueMeasurable (E i)) (n : Fin (2^k)) :
    LebesgueMeasurable (singleAtom E n) := by
  simp only [singleAtom]
  exact atom_measurable hE (fun i => Fin.elim0 i) ⟨n.val, by simp only [add_zero]; exact n.isLt⟩

/-- On a point in singleAtom n, the original sum equals atomValue n -/
lemma sum_indicator_eq_atomValue {d k : ℕ} (c : Fin k → ℝ) (E : Fin k → Set (EuclideanSpace' d))
    (n : Fin (2^k)) (x : EuclideanSpace' d) (hx : x ∈ singleAtom E n) :
    (∑ i : Fin k, (c i) * (E i).indicator' x) = atomValue c n := by
  simp only [atomValue]
  apply Finset.sum_congr rfl
  intro i _
  rw [mem_singleAtom_iff] at hx
  by_cases hbit : (n.val.testBit i.val) = true
  · simp only [hbit, ↓reduceIte]
    have hx_in : x ∈ E i := (hx i).mp hbit
    simp only [Set.indicator'_of_mem hx_in, mul_one]
  · have hbit_false : (n.val.testBit i.val) = false := Bool.eq_false_iff.mpr hbit
    have hx_out : x ∉ E i := fun h => hbit ((hx i).mpr h)
    simp only [Set.indicator'_of_notMem hx_out, mul_zero, hbit_false, Bool.false_eq_true,
      ↓reduceIte]

/-- The original function equals the sum over atoms with atomValue coefficients -/
lemma eq_sum_atomValue_indicator {d k : ℕ} (c : Fin k → ℝ) (E : Fin k → Set (EuclideanSpace' d)) :
    (∑ i : Fin k, (c i) • (E i).indicator') = ∑ n : Fin (2^k), (atomValue c n) • (singleAtom E n).indicator' := by
  classical
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have ⟨n, hn_mem, hn_unique⟩ := exists_unique_singleAtom E x
  have hrhs : (∑ m : Fin (2^k), atomValue c m * (singleAtom E m).indicator' x) = atomValue c n := by
    rw [Finset.sum_eq_single n]
    · simp only [Set.indicator'_of_mem hn_mem, mul_one]
    · intro m _ hm_ne
      have hx_notin : x ∉ singleAtom E m := fun h => hm_ne (hn_unique m h)
      simp only [Set.indicator'_of_notMem hx_notin, mul_zero]
    · intro h; exact absurd (Finset.mem_univ n) h
  rw [hrhs]
  exact sum_indicator_eq_atomValue c E n x hn_mem

end RealSimpleFunction.DisjointRepr

/-- Disjoint representation: any {name}`RealSimpleFunction` has an equivalent representation
    with pairwise disjoint, measurable sets. -/
lemma RealSimpleFunction.disjoint_representation {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) :
    ∃ (n:ℕ) (v: Fin n → ℝ) (A: Fin n → Set (EuclideanSpace' d)),
      (∀ i, LebesgueMeasurable (A i)) ∧
      Set.univ.PairwiseDisjoint A ∧
      f = ∑ i, (v i) • (A i).indicator' := by
  open UnsignedSimpleFunction.IntegralWellDef in
  obtain ⟨k, c, E, hmes, heq⟩ := hf
  use 2^k, UnsignedSimpleFunction.IntegralWellDef.atomValue c,
      UnsignedSimpleFunction.IntegralWellDef.singleAtom E
  refine ⟨?_, ?_, ?_⟩
  · exact fun i => DisjointRepr.singleAtom_measurable hmes i
  · exact UnsignedSimpleFunction.IntegralWellDef.singleAtom_pairwiseDisjoint E
  · rw [heq]
    exact DisjointRepr.eq_sum_atomValue_indicator c E

lemma RealSimpleFunction.pos {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : UnsignedSimpleFunction (EReal.pos_fun f) := by
  -- Use disjoint representation: f = ∑ i, v_i • A_i.indicator' with disjoint A_i
  obtain ⟨n, v, A, hA_meas, hA_disj, heq⟩ := hf.disjoint_representation
  -- The positive part is ∑ i, (max(v_i, 0)).toEReal • EReal.indicator(A_i)
  use n, fun i => (max (v i) 0).toEReal, A
  constructor
  · intro i
    constructor
    · exact hA_meas i
    · exact EReal.coe_nonneg.mpr (le_max_right (v i) 0)
  · ext x
    simp only [EReal.pos_fun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Since atoms are disjoint, x is in at most one atom
    by_cases hx_in : ∃ j, x ∈ A j
    · -- x is in exactly one atom due to disjointness (we use exists version)
      obtain ⟨j, hj⟩ := hx_in
      -- The sum on both sides only has one nonzero term
      have hlhs : f x = v j := by
        rw [heq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp only [Set.indicator'_of_mem hj, mul_one]
        · intro i _ hi_ne
          have hx_notin : x ∉ A i := by
            intro hx_in_i
            have := hA_disj (Set.mem_univ i) (Set.mem_univ j) hi_ne
            simp only [Function.onFun, Set.disjoint_left] at this
            exact this hx_in_i hj
          simp only [Set.indicator'_of_notMem hx_notin, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hrhs : (∑ i : Fin n, (max (v i) 0).toEReal * EReal.indicator (A i) x) =
                  (max (v j) 0).toEReal := by
        rw [Finset.sum_eq_single j]
        · simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem hj, EReal.coe_one, mul_one]
        · intro i _ hi_ne
          have hx_notin : x ∉ A i := by
            intro hx_in_i
            have := hA_disj (Set.mem_univ i) (Set.mem_univ j) hi_ne
            simp only [Function.onFun, Set.disjoint_left] at this
            exact this hx_in_i hj
          simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem hx_notin, EReal.coe_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hlhs, hrhs]
    · -- x is not in any atom, so f(x) = 0
      push Not at hx_in
      have hlhs : f x = 0 := by
        rw [heq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro i _
        simp only [Set.indicator'_of_notMem (hx_in i), mul_zero]
      have hrhs : (∑ i : Fin n, (max (v i) 0).toEReal * EReal.indicator (A i) x) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp only [EReal.indicator, Real.EReal_fun, Set.indicator'_of_notMem (hx_in i), EReal.coe_zero, mul_zero]
      rw [hlhs, hrhs]
      simp only [max_self, EReal.coe_zero]

lemma RealSimpleFunction.neg {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : UnsignedSimpleFunction (EReal.neg_fun f) := by
  -- neg_fun f = pos_fun (-f), and -f = (-1) • f is a simple function
  have h : EReal.neg_fun f = EReal.pos_fun ((-1 : ℝ) • f) := by
    ext x; simp only [EReal.neg_fun, EReal.pos_fun, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [h]
  exact (hf.smul (-1)).pos

noncomputable def RealSimpleFunction.integ {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : ℝ := (hf.pos).integ.toReal - (hf.neg).integ.toReal

lemma ComplexSimpleFunction.re {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : RealSimpleFunction (Complex.re_fun f) := by
  -- If f = ∑ i, c_i • Complex.indicator(E_i), then Re(f) = ∑ i, Re(c_i) • indicator'(E_i)
  obtain ⟨k, c, E, hmes, heq⟩ := hf
  use k, fun i => (c i).re, E
  constructor
  · exact hmes
  · ext x
    simp only [Complex.re_fun, heq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Goal: (∑ i, c i * Complex.indicator (E i) x).re = ∑ i, (c i).re * (E i).indicator' x
    rw [Complex.re_sum]
    congr 1; ext i
    -- Goal: (c i * Complex.indicator (E i) x).re = (c i).re * (E i).indicator' x
    simp only [Complex.indicator, Real.complex_fun]
    rw [Complex.re_mul_ofReal]

lemma ComplexSimpleFunction.im {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : RealSimpleFunction (Complex.im_fun f) := by
  -- If f = ∑ i, c_i • Complex.indicator(E_i), then Im(f) = ∑ i, Im(c_i) • indicator'(E_i)
  obtain ⟨k, c, E, hmes, heq⟩ := hf
  use k, fun i => (c i).im, E
  constructor
  · exact hmes
  · ext x
    simp only [Complex.im_fun, heq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Goal: (∑ i, c i * Complex.indicator (E i) x).im = ∑ i, (c i).im * (E i).indicator' x
    rw [Complex.im_sum]
    congr 1; ext i
    -- Goal: (c i * Complex.indicator (E i) x).im = (c i).im * (E i).indicator' x
    simp only [Complex.indicator, Real.complex_fun]
    rw [Complex.im_mul_ofReal]

noncomputable def ComplexSimpleFunction.integ {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : ℂ :=
  hf.re.integ + Complex.I * hf.im.integ

private lemma UnsignedSimpleFunction.integ_nonneg {d:ℕ} {f: EuclideanSpace' d → EReal}
    (hf: UnsignedSimpleFunction f) : 0 ≤ hf.integ := by
  have ⟨k, c, E, hmes_nonneg, heq⟩ := hf
  rw [hf.integral_eq (fun i => (hmes_nonneg i).1) (fun i => (hmes_nonneg i).2) heq]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hmes_nonneg i).2 (Lebesgue_outer_measure.nonneg _))

private lemma RealSimpleFunction.pos_integ_lt_top {d:ℕ} {f: EuclideanSpace' d → ℝ}
    {hf: RealSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) : (hf.pos).integ < ⊤ := by
  have hle : (hf.pos).integ ≤ (hf.abs).integ := by
    apply UnsignedSimpleFunction.integral_le_integral_of_aeLe hf.pos hf.abs
    apply AlmostAlways.ofAlways
    intro x
    simp only [EReal.pos_fun, EReal.abs_fun, Real.norm_eq_abs]
    exact EReal.coe_le_coe_iff.mpr (max_le (le_abs_self _) (abs_nonneg _))
  exact lt_of_le_of_lt hle hf_integ

private lemma RealSimpleFunction.neg_integ_lt_top {d:ℕ} {f: EuclideanSpace' d → ℝ}
    {hf: RealSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) : (hf.neg).integ < ⊤ := by
  have hle : (hf.neg).integ ≤ (hf.abs).integ := by
    apply UnsignedSimpleFunction.integral_le_integral_of_aeLe hf.neg hf.abs
    apply AlmostAlways.ofAlways
    intro x
    simp only [EReal.neg_fun, EReal.abs_fun, Real.norm_eq_abs]
    exact EReal.coe_le_coe_iff.mpr (max_le (neg_le_abs _) (abs_nonneg _))
  exact lt_of_le_of_lt hle hf_integ

private lemma RealSimpleFunction.integ_eq_of_aeEqual {d:ℕ} {f g: EuclideanSpace' d → ℝ}
    (hf: RealSimpleFunction f) (hg: RealSimpleFunction g) (h_ae: AlmostEverywhereEqual f g) :
    hf.integ = hg.integ := by
  have hpos : (hf.pos).integ = (hg.pos).integ := by
    apply UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hf.pos hg.pos
    exact h_ae.mp (fun x hx => by simp [EReal.pos_fun, hx])
  have hneg : (hf.neg).integ = (hg.neg).integ := by
    apply UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hf.neg hg.neg
    exact h_ae.mp (fun x hx => by simp [EReal.neg_fun, hx])
  simp only [RealSimpleFunction.integ, hpos, hneg]

private lemma EReal.eq_coe_toReal_of_nonneg_lt_top {a : EReal} (hnn : 0 ≤ a) (hlt : a < ⊤) :
    a = (a.toReal : EReal) :=
  (EReal.coe_toReal (ne_of_lt hlt) (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn))).symm

lemma RealSimpleFunction.absolutelyIntegrable_iff {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : hf.AbsolutelyIntegrable ↔ Lebesgue_measure (Support f) < ⊤ := by
  -- [Exercise solution]
  unfold RealSimpleFunction.AbsolutelyIntegrable
  rw [UnsignedSimpleFunction.integral_finite_iff hf.abs]
  have hae : AlmostAlways (fun x ↦ EReal.abs_fun f x < ⊤) := by
    apply AlmostAlways.ofAlways
    intro x
    simp only [EReal.abs_fun]
    exact EReal.coe_lt_top _
  have hsupp : Support (EReal.abs_fun f) = Support f := by
    ext x
    simp only [Support, Set.mem_ofPred_eq, EReal.abs_fun, ne_eq, EReal.coe_eq_zero, norm_eq_zero]
  rw [hsupp]
  exact ⟨fun h => h.2, fun h => ⟨hae, h⟩⟩

lemma ComplexSimpleFunction.absolutelyIntegrable_iff {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : hf.AbsolutelyIntegrable ↔ Lebesgue_measure (Support f) < ⊤ := by
  -- [Exercise solution]
  unfold ComplexSimpleFunction.AbsolutelyIntegrable
  rw [UnsignedSimpleFunction.integral_finite_iff hf.abs]
  have hae : AlmostAlways (fun x ↦ EReal.abs_fun f x < ⊤) := by
    apply AlmostAlways.ofAlways
    intro x
    simp only [EReal.abs_fun]
    exact EReal.coe_lt_top _
  have hsupp : Support (EReal.abs_fun f) = Support f := by
    ext x
    simp only [Support, Set.mem_ofPred_eq, EReal.abs_fun, ne_eq, EReal.coe_eq_zero, norm_eq_zero]
  rw [hsupp]
  exact ⟨fun h => h.2, fun h => ⟨hae, h⟩⟩

private lemma ComplexSimpleFunction.re_absolutelyIntegrable {d:ℕ} {f: EuclideanSpace' d → ℂ}
    {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) :
    hf.re.AbsolutelyIntegrable := by
  rw [RealSimpleFunction.absolutelyIntegrable_iff]
  rw [ComplexSimpleFunction.absolutelyIntegrable_iff] at hf_integ
  have hsub : Support (Complex.re_fun f) ⊆ Support f := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Complex.re_fun] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_integ

private lemma ComplexSimpleFunction.im_absolutelyIntegrable {d:ℕ} {f: EuclideanSpace' d → ℂ}
    {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) :
    hf.im.AbsolutelyIntegrable := by
  rw [RealSimpleFunction.absolutelyIntegrable_iff]
  rw [ComplexSimpleFunction.absolutelyIntegrable_iff] at hf_integ
  have hsub : Support (Complex.im_fun f) ⊆ Support f := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Complex.im_fun] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_integ

private lemma Lebesgue_measure_union_lt_top {d:ℕ} {A B : Set (EuclideanSpace' d)}
    (hA : Lebesgue_measure A < ⊤) (hB : Lebesgue_measure B < ⊤) :
    Lebesgue_measure (A ∪ B) < ⊤ := by
  let S : Fin 2 → Set (EuclideanSpace' d) := ![A, B]
  have h_eq : A ∪ B = ⋃ i : Fin 2, S i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, S]
    constructor
    · intro h
      cases h with
      | inl ha => exact ⟨0, by simp [ha]⟩
      | inr hb => exact ⟨1, by simp [hb]⟩
    · intro ⟨i, hi⟩
      fin_cases i
      · left; exact hi
      · right; exact hi
  calc Lebesgue_measure (A ∪ B)
      = Lebesgue_outer_measure (⋃ i : Fin 2, S i) := by rw [h_eq]; rfl
    _ ≤ ∑ i : Fin 2, Lebesgue_outer_measure (S i) := Lebesgue_outer_measure.finite_union_le S
    _ = Lebesgue_measure A + Lebesgue_measure B := by simp [Fin.sum_univ_two, S]; rfl
    _ < ⊤ := EReal.add_lt_top (ne_of_lt hA) (ne_of_lt hB)

lemma RealSimpleFunction.AbsolutelyIntegrable.add {d:ℕ} {f g: EuclideanSpace' d → ℝ} {hf: RealSimpleFunction f} {hg: RealSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) :
  (hf.add hg).AbsolutelyIntegrable := by
  -- [Exercise solution]
  rw [RealSimpleFunction.absolutelyIntegrable_iff] at hf_integ hg_integ ⊢
  have hsub : Support (f + g) ⊆ Support f ∪ Support g := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by simp [h.1, h.2])
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) (Lebesgue_measure_union_lt_top hf_integ hg_integ)

lemma ComplexSimpleFunction.AbsolutelyIntegrable.add {d:ℕ} {f g: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} {hg: ComplexSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) :
  (hf.add hg).AbsolutelyIntegrable := by
  -- [Exercise solution]
  rw [ComplexSimpleFunction.absolutelyIntegrable_iff] at hf_integ hg_integ ⊢
  have hsub : Support (f + g) ⊆ Support f ∪ Support g := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by simp [h.1, h.2])
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) (Lebesgue_measure_union_lt_top hf_integ hg_integ)

lemma RealSimpleFunction.AbsolutelyIntegrable.smul {d:ℕ} {f: EuclideanSpace' d → ℝ} {hf: RealSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) (a: ℝ) :
  (hf.smul a).AbsolutelyIntegrable := by
  -- [Exercise solution]
  rw [RealSimpleFunction.absolutelyIntegrable_iff] at hf_integ ⊢
  have hsub : Support (a • f) ⊆ Support f := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    intro hf0
    apply hx
    simp [hf0]
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_integ

lemma ComplexSimpleFunction.AbsolutelyIntegrable.smul {d:ℕ} {f: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) (a: ℂ) :
  (hf.smul a).AbsolutelyIntegrable := by
  -- [Exercise solution]
  rw [ComplexSimpleFunction.absolutelyIntegrable_iff] at hf_integ ⊢
  have hsub : Support (a • f) ⊆ Support f := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    intro hf0
    apply hx
    simp [hf0]
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_integ

lemma ComplexSimpleFunction.AbsolutelyIntegrable.conj {d:ℕ} {f: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) :
  (hf.conj).AbsolutelyIntegrable := by
  -- [Exercise solution]
  rw [ComplexSimpleFunction.absolutelyIntegrable_iff] at hf_integ ⊢
  have hsub : Support (Complex.conj_fun f) ⊆ Support f := by
    intro x hx
    simp only [Support, Set.mem_ofPred_eq, Complex.conj_fun] at hx ⊢
    intro hf0
    apply hx
    simp [hf0]
  exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_integ

/-- Exercise 1.3.2 (i) ({lit}`*`-linearity, sum) -/
lemma RealSimpleFunction.integ_add {d:ℕ} {f g: EuclideanSpace' d → ℝ} {hf: RealSimpleFunction f} {hg: RealSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) : (hf.add hg).integ = hf.integ + hg.integ := by
  -- [Exercise solution]
  have hfg_integ := hf_integ.add hg_integ
  have hfun_eq : EReal.pos_fun (f + g) + EReal.neg_fun f + EReal.neg_fun g =
      EReal.neg_fun (f + g) + EReal.pos_fun f + EReal.pos_fun g := by
    ext x
    simp only [Pi.add_apply, EReal.pos_fun, EReal.neg_fun]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    have hfg : max (f x + g x) 0 - max (-(f x + g x)) 0 = f x + g x := by
      cases le_total (f x + g x) 0 with
      | inl h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      | inr h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hf_eq : max (f x) 0 - max (-f x) 0 = f x := by
      cases le_total (f x) 0 with
      | inl h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      | inr h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hg_eq : max (g x) 0 - max (-g x) 0 = g x := by
      cases le_total (g x) 0 with
      | inl h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      | inr h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    linarith
  have hlhs_usf := ((hf.add hg).pos.add hf.neg).add hg.neg
  have hrhs_usf := ((hf.add hg).neg.add hf.pos).add hg.pos
  have hint_eq : hlhs_usf.integ = hrhs_usf.integ := by
    apply UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hlhs_usf hrhs_usf
    apply AlmostAlways.ofAlways
    intro x
    exact congr_fun hfun_eq x
  rw [UnsignedSimpleFunction.integral_add ((hf.add hg).pos.add hf.neg) hg.neg,
      UnsignedSimpleFunction.integral_add (hf.add hg).pos hf.neg,
      UnsignedSimpleFunction.integral_add ((hf.add hg).neg.add hf.pos) hg.pos,
      UnsignedSimpleFunction.integral_add (hf.add hg).neg hf.pos] at hint_eq
  have h1 := EReal.eq_coe_toReal_of_nonneg_lt_top (hf.add hg).pos.integ_nonneg (pos_integ_lt_top hfg_integ)
  have h2 := EReal.eq_coe_toReal_of_nonneg_lt_top hf.neg.integ_nonneg (neg_integ_lt_top hf_integ)
  have h3 := EReal.eq_coe_toReal_of_nonneg_lt_top hg.neg.integ_nonneg (neg_integ_lt_top hg_integ)
  have h4 := EReal.eq_coe_toReal_of_nonneg_lt_top (hf.add hg).neg.integ_nonneg (neg_integ_lt_top hfg_integ)
  have h5 := EReal.eq_coe_toReal_of_nonneg_lt_top hf.pos.integ_nonneg (pos_integ_lt_top hf_integ)
  have h6 := EReal.eq_coe_toReal_of_nonneg_lt_top hg.pos.integ_nonneg (pos_integ_lt_top hg_integ)
  rw [h1, h2, h3, h4, h5, h6] at hint_eq
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at hint_eq
  have hreal := EReal.coe_eq_coe_iff.mp hint_eq
  simp only [RealSimpleFunction.integ]
  linarith

lemma ComplexSimpleFunction.integ_add {d:ℕ} {f g: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} {hg: ComplexSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) : (hf.add hg).integ = hf.integ + hg.integ := by
  -- [Exercise solution]
  have hre_eq : Complex.re_fun (f + g) = Complex.re_fun f + Complex.re_fun g := by
    ext x; simp [Complex.re_fun]
  have him_eq : Complex.im_fun (f + g) = Complex.im_fun f + Complex.im_fun g := by
    ext x; simp [Complex.im_fun]
  have hre_integ : (hf.add hg).re.integ = hf.re.integ + hg.re.integ := by
    calc (hf.add hg).re.integ
        = (hf.re.add hg.re).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hre_eq x))
      _ = hf.re.integ + hg.re.integ :=
          RealSimpleFunction.integ_add (re_absolutelyIntegrable hf_integ) (re_absolutelyIntegrable hg_integ)
  have him_integ : (hf.add hg).im.integ = hf.im.integ + hg.im.integ := by
    calc (hf.add hg).im.integ
        = (hf.im.add hg.im).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun him_eq x))
      _ = hf.im.integ + hg.im.integ :=
          RealSimpleFunction.integ_add (im_absolutelyIntegrable hf_integ) (im_absolutelyIntegrable hg_integ)
  simp only [ComplexSimpleFunction.integ, hre_integ, him_integ]
  push_cast
  ring

/-- Exercise 1.3.2 (i) ({lit}`*`-linearity, scalar multiple) -/
lemma RealSimpleFunction.integ_smul {d:ℕ} {f: EuclideanSpace' d → ℝ} {hf: RealSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) (a: ℝ) : (hf.smul a).integ = a * hf.integ := by
  -- [Exercise solution]
  have hpos_coe := EReal.eq_coe_toReal_of_nonneg_lt_top hf.pos.integ_nonneg (pos_integ_lt_top hf_integ)
  have hneg_coe := EReal.eq_coe_toReal_of_nonneg_lt_top hf.neg.integ_nonneg (neg_integ_lt_top hf_integ)
  by_cases ha : 0 ≤ a
  · have ha_ereal : (a.toEReal) ≥ 0 := EReal.coe_nonneg.mpr ha
    have hpos_eq : EReal.pos_fun (a • f) = a.toEReal • EReal.pos_fun f := by
      ext x
      simp only [EReal.pos_fun, Pi.smul_apply, smul_eq_mul]
      rw [← EReal.coe_mul]
      congr 1
      by_cases hx : 0 ≤ f x
      · simp [max_eq_left hx, max_eq_left (mul_nonneg ha hx)]
      · have hx' : f x ≤ 0 := le_of_not_ge hx
        simp [max_eq_right hx', max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hx')]
    have hneg_eq : EReal.neg_fun (a • f) = a.toEReal • EReal.neg_fun f := by
      ext x
      simp only [EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
      rw [← EReal.coe_mul]
      congr 1
      by_cases hx : 0 ≤ f x
      · simp [max_eq_right (neg_nonpos.mpr hx), max_eq_right (neg_nonpos.mpr (mul_nonneg ha hx))]
      · have hx' : f x ≤ 0 := le_of_not_ge hx
        have hneg_nn : 0 ≤ -f x := neg_nonneg.mpr hx'
        have ha_neg : 0 ≤ -(a * f x) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha hx')
        rw [max_eq_left ha_neg, max_eq_left hneg_nn]
        ring
    have hpos_int : (hf.smul a).pos.integ = a.toEReal * hf.pos.integ := by
      calc (hf.smul a).pos.integ
          = (hf.pos.smul ha_ereal).integ :=
            UnsignedSimpleFunction.integral_eq_integral_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hpos_eq x))
        _ = a.toEReal * hf.pos.integ := UnsignedSimpleFunction.integral_smul hf.pos ha_ereal
    have hneg_int : (hf.smul a).neg.integ = a.toEReal * hf.neg.integ := by
      calc (hf.smul a).neg.integ
          = (hf.neg.smul ha_ereal).integ :=
            UnsignedSimpleFunction.integral_eq_integral_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hneg_eq x))
        _ = a.toEReal * hf.neg.integ := UnsignedSimpleFunction.integral_smul hf.neg ha_ereal
    rw [hpos_coe] at hpos_int
    rw [hneg_coe] at hneg_int
    rw [← EReal.coe_mul] at hpos_int hneg_int
    simp only [RealSimpleFunction.integ, hpos_int, hneg_int, EReal.toReal_coe]
    ring
  · have ha_neg : 0 ≤ -a := by linarith
    have ha_ereal : ((-a).toEReal) ≥ 0 := EReal.coe_nonneg.mpr ha_neg
    have hpos_eq : EReal.pos_fun (a • f) = (-a).toEReal • EReal.neg_fun f := by
      ext x
      simp only [EReal.pos_fun, EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
      rw [← EReal.coe_mul]
      congr 1
      by_cases hx : 0 ≤ f x
      · have hmul : a * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hx
        simp [max_eq_right hmul, max_eq_right (neg_nonpos.mpr hx)]
      · have hx' : f x ≤ 0 := le_of_not_ge hx
        have hmul : 0 ≤ a * f x := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) hx'
        rw [max_eq_left hmul, max_eq_left (neg_nonneg.mpr hx')]
        ring
    have hneg_eq : EReal.neg_fun (a • f) = (-a).toEReal • EReal.pos_fun f := by
      ext x
      simp only [EReal.neg_fun, EReal.pos_fun, Pi.smul_apply, smul_eq_mul]
      rw [← EReal.coe_mul]
      congr 1
      by_cases hx : 0 ≤ f x
      · have hmul : a * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hx
        rw [max_eq_left (neg_nonneg.mpr hmul), max_eq_left hx]
        ring
      · have hx' : f x ≤ 0 := le_of_not_ge hx
        have hmul : 0 ≤ a * f x := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) hx'
        simp [max_eq_right (neg_nonpos.mpr hmul), max_eq_right hx']
    have hpos_int : (hf.smul a).pos.integ = (-a).toEReal * hf.neg.integ := by
      calc (hf.smul a).pos.integ
          = (hf.neg.smul ha_ereal).integ :=
            UnsignedSimpleFunction.integral_eq_integral_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hpos_eq x))
        _ = (-a).toEReal * hf.neg.integ := UnsignedSimpleFunction.integral_smul hf.neg ha_ereal
    have hneg_int : (hf.smul a).neg.integ = (-a).toEReal * hf.pos.integ := by
      calc (hf.smul a).neg.integ
          = (hf.pos.smul ha_ereal).integ :=
            UnsignedSimpleFunction.integral_eq_integral_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hneg_eq x))
        _ = (-a).toEReal * hf.pos.integ := UnsignedSimpleFunction.integral_smul hf.pos ha_ereal
    rw [hneg_coe] at hpos_int
    rw [hpos_coe] at hneg_int
    rw [← EReal.coe_mul] at hpos_int hneg_int
    simp only [RealSimpleFunction.integ, hpos_int, hneg_int, EReal.toReal_coe]
    ring

lemma ComplexSimpleFunction.integ_smul {d:ℕ} {f: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) (a: ℂ) : (hf.smul a).integ = a * hf.integ := by
  -- [Exercise solution]
  have hre_eq : Complex.re_fun (a • f) = a.re • Complex.re_fun f + (-a.im) • Complex.im_fun f := by
    ext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_re]
    ring
  have him_eq : Complex.im_fun (a • f) = a.im • Complex.re_fun f + a.re • Complex.im_fun f := by
    ext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im]
    ring
  have hre_int := re_absolutelyIntegrable hf_integ
  have him_int := im_absolutelyIntegrable hf_integ
  have hre_integ : (hf.smul a).re.integ = a.re * hf.re.integ - a.im * hf.im.integ := by
    calc (hf.smul a).re.integ
        = ((hf.re.smul a.re).add (hf.im.smul (-a.im))).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hre_eq x))
      _ = (hf.re.smul a.re).integ + (hf.im.smul (-a.im)).integ :=
          RealSimpleFunction.integ_add (hre_int.smul a.re) (him_int.smul (-a.im))
      _ = a.re * hf.re.integ + (-a.im) * hf.im.integ := by
          rw [RealSimpleFunction.integ_smul hre_int a.re, RealSimpleFunction.integ_smul him_int (-a.im)]
      _ = a.re * hf.re.integ - a.im * hf.im.integ := by ring
  have him_integ : (hf.smul a).im.integ = a.im * hf.re.integ + a.re * hf.im.integ := by
    calc (hf.smul a).im.integ
        = ((hf.re.smul a.im).add (hf.im.smul a.re)).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun him_eq x))
      _ = (hf.re.smul a.im).integ + (hf.im.smul a.re).integ :=
          RealSimpleFunction.integ_add (hre_int.smul a.im) (him_int.smul a.re)
      _ = a.im * hf.re.integ + a.re * hf.im.integ := by
          rw [RealSimpleFunction.integ_smul hre_int a.im, RealSimpleFunction.integ_smul him_int a.re]
  simp only [ComplexSimpleFunction.integ, hre_integ, him_integ]
  conv_rhs => rw [← Complex.re_add_im a]
  apply Complex.ext
  · simp
  · simp; ring

/-- Exercise 1.3.2 (i) ({lit}`*`-linearity, conjugation) -/
lemma ComplexSimpleFunction.integral_conj {d:ℕ} {f: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} (hf_integ: hf.AbsolutelyIntegrable) : (hf.conj).integ = (starRingEnd ℂ) hf.integ := by
  -- [Exercise solution]
  have hre_eq : Complex.re_fun (Complex.conj_fun f) = Complex.re_fun f := by
    ext x; simp [Complex.re_fun, Complex.conj_fun]
  have him_eq : Complex.im_fun (Complex.conj_fun f) = (-1 : ℝ) • Complex.im_fun f := by
    ext x; simp [Complex.im_fun, Complex.conj_fun]
  have him_int := im_absolutelyIntegrable hf_integ
  have hre_integ : (hf.conj).re.integ = hf.re.integ :=
    RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hre_eq x))
  have him_integ : (hf.conj).im.integ = -hf.im.integ := by
    calc (hf.conj).im.integ
        = (hf.im.smul (-1 : ℝ)).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun him_eq x))
      _ = (-1 : ℝ) * hf.im.integ := RealSimpleFunction.integ_smul him_int (-1)
      _ = -hf.im.integ := by ring
  simp only [ComplexSimpleFunction.integ, hre_integ, him_integ]
  simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Exercise 1.3.2 (ii) (equivalence) -/
lemma RealSimpleFunction.integral_eq_integral_of_aeEqual {d:ℕ} {f g: EuclideanSpace' d → ℝ} {hf: RealSimpleFunction f} {hg: RealSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) (h_ae: AlmostEverywhereEqual f g) : hf.integ = hg.integ := by
  -- [Exercise solution]
  let _ := hf_integ
  let _ := hg_integ
  exact RealSimpleFunction.integ_eq_of_aeEqual hf hg h_ae

lemma ComplexSimpleFunction.integral_eq_integral_of_aeEqual {d:ℕ} {f g: EuclideanSpace' d → ℂ} {hf: ComplexSimpleFunction f} {hg: ComplexSimpleFunction g} (hf_integ: hf.AbsolutelyIntegrable) (hg_integ: hg.AbsolutelyIntegrable) (h_ae: AlmostEverywhereEqual f g) : hf.integ = hg.integ := by
  -- [Exercise solution]
  let _ := hf_integ
  let _ := hg_integ
  have hre_ae : AlmostEverywhereEqual (Complex.re_fun f) (Complex.re_fun g) :=
    h_ae.mp (fun x hx => by simp [Complex.re_fun, hx])
  have him_ae : AlmostEverywhereEqual (Complex.im_fun f) (Complex.im_fun g) :=
    h_ae.mp (fun x hx => by simp [Complex.im_fun, hx])
  have hre := RealSimpleFunction.integ_eq_of_aeEqual hf.re hg.re hre_ae
  have him := RealSimpleFunction.integ_eq_of_aeEqual hf.im hg.im him_ae
  simp only [ComplexSimpleFunction.integ, hre, him]

/-- Exercise 1.3.2(iii) (Compatibility with Lebesgue measure, indicator) -/
lemma RealSimpleFunction.indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
  RealSimpleFunction (E.indicator') := by
  use 1, fun _ => (1 : ℝ), fun _ => E
  constructor
  · intro
    exact hE
  · ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_one]
    simp

lemma ComplexSimpleFunction.indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
  ComplexSimpleFunction (Complex.indicator E) := by
  use 1, fun _ => (1 : ℂ), fun _ => E
  constructor
  · intro
    exact hE
  · ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_one]
    simp [Complex.indicator, Real.complex_fun]

/-- Exercise 1.3.2(iii) (Compatibility with Lebesgue measure, integral of an indicator) -/
lemma RealSimpleFunction.integral_indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hfin: Lebesgue_measure E < ⊤): (RealSimpleFunction.indicator hE).integ = (Lebesgue_measure E).toReal := by
  -- [Exercise solution]
  let _ := hfin
  have hpos_eq : EReal.pos_fun E.indicator' = Real.toEReal ∘ E.indicator' := by
    ext x
    simp only [EReal.pos_fun, Function.comp_apply]
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  have hpos_int : ((RealSimpleFunction.indicator hE).pos).integ = Lebesgue_measure E := by
    calc ((RealSimpleFunction.indicator hE).pos).integ
        = (UnsignedSimpleFunction.indicator hE).integ :=
          UnsignedSimpleFunction.integral_eq_integral_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hpos_eq x))
      _ = Lebesgue_measure E := UnsignedSimpleFunction.integral_indicator hE
  have hneg_int : ((RealSimpleFunction.indicator hE).neg).integ = 0 := by
    rw [UnsignedSimpleFunction.integral_eq_zero_iff]
    apply AlmostAlways.ofAlways
    intro x
    simp only [EReal.neg_fun]
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  simp only [RealSimpleFunction.integ, hpos_int, hneg_int, EReal.toReal_zero, sub_zero]

lemma ComplexSimpleFunction.integral_indicator {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hfin: Lebesgue_measure E < ⊤): (ComplexSimpleFunction.indicator hE).integ = (Lebesgue_measure E).toReal := by
  -- [Exercise solution]
  have hre_eq : Complex.re_fun (Complex.indicator E) = E.indicator' := by
    ext x
    simp [Complex.re_fun, Complex.indicator, Real.complex_fun]
  have hre_int : ((ComplexSimpleFunction.indicator hE).re).integ = (Lebesgue_measure E).toReal := by
    calc ((ComplexSimpleFunction.indicator hE).re).integ
        = (RealSimpleFunction.indicator hE).integ :=
          RealSimpleFunction.integ_eq_of_aeEqual _ _ (AlmostAlways.ofAlways (fun x => congr_fun hre_eq x))
      _ = (Lebesgue_measure E).toReal := RealSimpleFunction.integral_indicator hE hfin
  have him_pos : (((ComplexSimpleFunction.indicator hE).im).pos).integ = 0 := by
    rw [UnsignedSimpleFunction.integral_eq_zero_iff]
    apply AlmostAlways.ofAlways
    intro x
    simp [EReal.pos_fun, Complex.im_fun, Complex.indicator, Real.complex_fun]
  have him_neg : (((ComplexSimpleFunction.indicator hE).im).neg).integ = 0 := by
    rw [UnsignedSimpleFunction.integral_eq_zero_iff]
    apply AlmostAlways.ofAlways
    intro x
    simp [EReal.neg_fun, Complex.im_fun, Complex.indicator, Real.complex_fun]
  have him_int : ((ComplexSimpleFunction.indicator hE).im).integ = 0 := by
    simp [RealSimpleFunction.integ, him_pos, him_neg]
  simp [ComplexSimpleFunction.integ, hre_int, him_int]
