import Mathlib.Tactic
import Analysis.Section_9_8
import Analysis.Section_11_5

/-!
# Analysis I, Section 11.6: Riemann integrability of monotone functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Riemann integrability of monotone functions.

-/

namespace Chapter11
open Chapter9 BoundedInterval

set_option maxHeartbeats 300000 in
/-- Proposition 11.6.1 (i) -/
theorem integ_of_monotone {a b:ℝ} {f:ℝ → ℝ} (hf: MonotoneOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := by
  -- This proof is adapted from the structure of the original text.
  by_cases hab : 0 < b-a
  swap
  . apply (integ_on_subsingleton _).1; rw [←BoundedInterval.length_of_subsingleton]; aesop
  have hbound := BddOn.of_monotone hf
  set I := Icc a b
  have hab' : a ≤ b := by linarith
  have (ε:ℝ) (hε: 0 < ε) : upper_integral f I - lower_integral f I ≤ ((f b - f a) * (b-a)) *ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
    have hNpos : 0 < N := by rify; linarith [show 0 < 1/ε by positivity]
    set δ := (b-a)/N
    have hδpos : 0 < δ := by positivity
    have hbeq : b = a + δ*N := by simp [δ]; field_simp; linarith
    set e : ℕ ↪ BoundedInterval := {
      toFun j := Ico (a + δ*j) (a + δ*(j+1))
      inj' := show Function.Injective _ by
        intro j k hjk; simp at hjk; obtain _ | _ := hjk <;> linarith
    }
    set P : Partition I := {
      intervals := insert (Icc b b) (.map e (.range N))
      exists_unique := by
        intro x hx; simp; by_cases hb: x = b
        . apply ExistsUnique.intro (Icc b b)
          . simp [hb, mem_iff]
          rintro J ⟨ rfl | ⟨ j, hA, rfl ⟩, hJb ⟩; rfl
          simp [e, mem_iff, hb, hbeq] at hJb
          replace hJb := hJb.2
          rw [mul_lt_mul_iff_of_pos_left hδpos] at hJb
          norm_cast at hJb; linarith
        simp [I, mem_iff] at hx
        set j := ⌊ (x-a)/δ ⌋₊
        have hxa : 0 ≤ x-a := by linarith
        have hxaδ : 0 ≤ (x-a)/δ := by positivity
        have hxb : x < b := lt_of_le_of_ne hx.2 hb
        have hxj : x ∈ e j := by
          simp [e, mem_iff, j]; constructor
          . calc
              _ ≤ a + δ * ((x-a)/δ) := by gcongr; grind [Nat.floor_le]
              _ = x := by grind
          calc
            _ = a + δ * ((x-a)/δ) := by field_simp; linarith
            _ < _ := by gcongr; apply Nat.lt_floor_add_one
        apply ExistsUnique.intro (e j)
        . refine ⟨ ?_, hxj ⟩; right; use j; simp [j, Nat.floor_lt hxaδ, div_lt_iff₀' hδpos]; linarith
        rintro J ⟨ rfl | ⟨ k, hk, rfl ⟩, hxJ ⟩
        . simp [mem_iff] at hxJ; grind
        simp [mem_iff, e] at hxJ hxj
        obtain hjk | rfl | hjk := lt_trichotomy j k
        . replace hjk : δ*((j:ℝ)+1) ≤ δ*(k:ℝ) := by rw [mul_le_mul_iff_of_pos_left hδpos]; norm_cast
          linarith
        . rfl
        replace hjk : δ*((k:ℝ)+1) ≤ δ*(j:ℝ) := by rw [mul_le_mul_iff_of_pos_left hδpos]; norm_cast
        linarith
      contains J hJ := by
        simp at hJ; obtain rfl | ⟨ j, hj, rfl ⟩ := hJ <;> simp [subset_iff, e, I]
        . linarith
        apply Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc _ _)
        . simp; positivity
        simp [hbeq]; gcongr; norm_cast
    }
    have hup := calc
      upper_integral f I ≤ ∑ J ∈ P.intervals, (sSup (f '' (J:Set ℝ))) * |J|ₗ := upper_integ_le_upper_sum hbound P
      _ = ∑ j ∈ .range N, (sSup (f '' (Ico (a + δ*j) (a + δ*(j+1))))) * |Ico (a + δ*j) (a + δ*(j+1))|ₗ := by simp [P]; congr
      _ ≤ ∑ j ∈ .range N, f (a + δ*(j+1)) * δ := by
        apply Finset.sum_le_sum; intro j hj
        convert (mul_le_mul_iff_left₀ hδpos).mpr ?_
        . simp [length]; ring_nf; simp [le_of_lt hδpos]
        apply csSup_le
        . simp; grind
        intro y hy; simp at hy; obtain ⟨ x, ⟨ hx1, hx2 ⟩, rfl ⟩ := hy
        have : a + δ*(j+1) ≤ b := by simp [hbeq]; gcongr; norm_cast; grind
        have hδj : 0 ≤ δ*j := by positivity
        have hδj1 : 0 ≤ δ*(j+1) := by positivity
        apply hf _ _ (by order) <;> simp [I, hδj1, this]; grind
    have hdown := calc
      lower_integral f I ≥ ∑ J ∈ P.intervals, (sInf (f '' (J:Set ℝ))) * |J|ₗ :=
        lower_integ_ge_lower_sum hbound P
      _ = ∑ j ∈ .range N, (sInf (f '' (Ico (a + δ*j) (a + δ*(j+1))))) * |Ico (a + δ*j) (a + δ*(j+1))|ₗ := by simp [P]; congr
      _ ≥ ∑ j ∈ .range N, f (a + δ*j) * δ := by
        apply Finset.sum_le_sum; intro j hj
        convert (mul_le_mul_iff_left₀ hδpos).mpr ?_
        . simp [length]; ring_nf; simp [le_of_lt hδpos]
        apply le_csInf
        . simp; grind
        intro y hy; simp at hy; obtain ⟨ x, ⟨ hx1, hx2 ⟩, rfl ⟩ := hy
        have hajb': a + δ*(j+1) ≤ b := by simp [hbeq]; gcongr; norm_cast; grind
        have hδj : 0 ≤ δ*j := by positivity
        have hδj1 : 0 ≤ δ*(j+1) := by positivity
        apply_rules [hf] <;> simp [I, hδj] <;> grind
    calc
      _ ≤ ∑ j ∈ .range N, f (a + δ*(j+1)) * δ - ∑ j ∈ .range N, f (a + δ*j) * δ := by linarith
      _ = (f b - f a) * δ := by
        rw [←Finset.sum_sub_distrib]
        have := Finset.sum_range_sub (fun n ↦ f (a + δ*n) * δ) N
        simp only [Nat.cast_add, Nat.cast_one] at this
        convert this using 1; simp [hbeq]; ring
      _ ≤ _ := by
        have : 0 ≤ f b - f a := by simp; apply hf <;> simp [I, hab']
        simp [mul_assoc, δ]; gcongr
        rw [div_le_iff₀', mul_comm, mul_assoc]
        nth_rewrite 1 [←mul_one (b-a)]
        gcongr; rw [←div_le_iff₀']; linarith
        all_goals positivity
  refine ⟨ hbound, ?_ ⟩
  observe low_le_up : lower_integral f I ≤ upper_integral f I
  linarith [nonneg_of_le_const_mul_eps this]


/-- Proposition 11.6.1 (ii) -/
theorem integ_of_antitone {a b:ℝ} {f:ℝ → ℝ} (hf: AntitoneOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := by
  rw [←neg_neg f]; apply (integ_of_monotone _).neg.1; convert hf.neg using 1

/-- Corollary 11.6.3 (i) / Exercise 11.6.1 -/
theorem integ_of_bdd_monotone {I:BoundedInterval} {f:ℝ → ℝ} (hbound: BddOn f I)
  (hf: MonotoneOn f I) : IntegrableOn f I := by
  -- [Exercise solution]
  by_cases hsing : |I|ₗ = 0
  · exact (integ_on_subsingleton hsing).1
  have hab : I.a < I.b := by
    by_contra! hle
    apply hsing
    simp [BoundedInterval.length, hle]
  obtain ⟨M, hM⟩ := hbound
  have hmid : (I.a + I.b) / 2 ∈ (I : Set ℝ) :=
    I.Ioo_subset _ (by simp only [mem_iff, set_Ioo, Set.mem_Ioo]; constructor <;> linarith)
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM _ hmid)
  classical
  let f' : ℝ → ℝ := fun x ↦ if x ∈ (I : Set ℝ) then f x else if x = I.a then -M else M
  have hf'_eq : Set.EqOn f f' I := by
    intro x hx
    dsimp only [f']
    split_ifs
    rfl
  have hf'_mono : MonotoneOn f' (Icc I.a I.b) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hxIcc : x ∈ Set.Icc I.a I.b := hx
    have hyIcc : y ∈ Set.Icc I.a I.b := hy
    simp only [Set.mem_Icc] at hxIcc hyIcc
    have h_endpt : ∀ z ∈ Set.Icc I.a I.b, z ∉ (I : Set ℝ) → z = I.a ∨ z = I.b := by
      intro z hz hzI
      by_contra hne
      push Not at hne
      have hzIoo : z ∈ (Ioo I.a I.b : Set ℝ) := by
        simp only [set_Ioo, Set.mem_Ioo]
        exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hne.1), lt_of_le_of_ne hz.2 hne.2⟩
      exact hzI (I.Ioo_subset z hzIoo)
    by_cases hxI : x ∈ (I : Set ℝ) <;> by_cases hyI : y ∈ (I : Set ℝ)
    · dsimp only [f']
      split_ifs
      exact hf hxI hyI hlt.le
    · have hy_ne_a : y ≠ I.a := by linarith
      have hfx : f x ≤ M := (abs_le.mp (hM x hxI)).2
      dsimp only [f']
      split_ifs
      exact hfx
    · have hx_ne_b : x ≠ I.b := by linarith
      have hxa : x = I.a := (h_endpt x hxIcc hxI).resolve_right hx_ne_b
      have hfy : -M ≤ f y := (abs_le.mp (hM y hyI)).1
      dsimp only [f']
      split_ifs
      exact hfy
    · have hx_ne_b : x ≠ I.b := by linarith
      have hy_ne_a : y ≠ I.a := by linarith
      have hxa : x = I.a := (h_endpt x hxIcc hxI).resolve_right hx_ne_b
      dsimp only [f']
      split_ifs
      linarith
  have hf'_int : IntegrableOn f' (Icc I.a I.b) := integ_of_monotone hf'_mono
  have hf'_intI : IntegrableOn f' I := hf'_int.mono' (BoundedInterval.subset_Icc I)
  refine ⟨⟨M, hM⟩, ?_⟩
  rw [lower_integral_congr hf'_eq, upper_integral_congr hf'_eq]
  exact hf'_intI.2

/-- Corollary 11.6.3 (ii) / Exercise 11.6.1 -/
theorem integ_of_bdd_antitone {I:BoundedInterval} {f:ℝ → ℝ} (hbound: BddOn f I)
  (hf: AntitoneOn f I) : IntegrableOn f I := by
  -- [Exercise solution]
  have hbound_neg : BddOn (-f) I := by
    obtain ⟨M, hM⟩ := hbound
    exact ⟨M, fun x hx ↦ by simpa using hM x hx⟩
  have hmono : MonotoneOn (-f) I := hf.neg
  have hint := (integ_of_bdd_monotone hbound_neg hmono).neg.1
  simpa using hint

/-- Proposition 11.6.4 (Integral test) -/
theorem summable_iff_integ_of_antitone {f:ℝ → ℝ} (hnon: ∀ x ≥ 0, f x ≥ 0)
  (hf: AntitoneOn f (.Ici 0)) :
  Summable (fun n:ℕ ↦ f n) ↔ ∃ M, ∀ N ≥ 0, integ f (Icc 0 N) ≤ M := by
  -- [Exercise solution]
  have hint_Icc : ∀ N ≥ (0 : ℝ), IntegrableOn f (Icc 0 N) := by
    intro N _
    apply integ_of_antitone
    exact hf.mono (fun x hx ↦ hx.1)
  have hint_unit : ∀ k : ℕ, IntegrableOn f (Icc (k : ℝ) (k + 1)) ∧
      f (k + 1 : ℝ) ≤ integ f (Icc (k : ℝ) (k + 1)) ∧
      integ f (Icc (k : ℝ) (k + 1)) ≤ f k := by
    intro k
    have hI : IntegrableOn f (Icc (k : ℝ) (k + 1)) :=
      integ_of_antitone (hf.mono (fun x hx ↦ le_trans (Nat.cast_nonneg k) hx.1))
    have hlen : |Icc (k : ℝ) (k + 1)|ₗ = 1 := by
      simp [BoundedInterval.length]
    have hconst_lo := IntegrableOn.const (f (k + 1 : ℝ)) (Icc (k : ℝ) (k + 1))
    have hconst_hi := IntegrableOn.const (f k) (Icc (k : ℝ) (k + 1))
    have hlo : f (k + 1 : ℝ) ≤ integ f (Icc (k : ℝ) (k + 1)) := by
      have hm : MajorizesOn f (fun _ ↦ f (k + 1 : ℝ)) (Icc (k : ℝ) (k + 1)) := by
        intro x hx
        simp only [set_Icc, Set.mem_Icc] at hx
        exact hf (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg k) hx.1))
          (Set.mem_Ici.mpr (by positivity)) hx.2
      have hle := hconst_lo.1.mono hI hm
      rw [hconst_lo.2, hlen, mul_one] at hle
      exact hle
    have hhi : integ f (Icc (k : ℝ) (k + 1)) ≤ f k := by
      have hm : MajorizesOn (fun _ ↦ f k) f (Icc (k : ℝ) (k + 1)) := by
        intro x hx
        simp only [set_Icc, Set.mem_Icc] at hx
        exact hf (Set.mem_Ici.mpr (Nat.cast_nonneg k))
          (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg k) hx.1)) hx.1
      have hle := hI.mono hconst_hi.1 hm
      rw [hconst_hi.2, hlen, mul_one] at hle
      exact hle
    exact ⟨hI, hlo, hhi⟩
  have hsum_integ : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) : ℝ)) ≤ integ f (Icc 0 (n : ℝ)) ∧
      integ f (Icc 0 (n : ℝ)) ≤ ∑ k ∈ Finset.range n, f k := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      have h0 := (integ_on_subsingleton (f := f) (I := Icc (0 : ℝ) 0) (by simp [length])).2
      rw [h0]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      have hjoin : (Icc 0 ((n + 1 : ℕ) : ℝ)).joins (Icc 0 (n : ℝ)) (Ioc (n : ℝ) (n + 1)) := by
        push_cast
        exact join_Icc_Ioc (Nat.cast_nonneg n) (by linarith)
      have hI := (hint_Icc ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)).join hjoin
      have heq : integ f (Ioc (n : ℝ) (n + 1)) = integ f (Icc (n : ℝ) (n + 1)) := by
        refine IntegrableOn.eq (I := Icc (n : ℝ) (n + 1)) (J := Ioc (n : ℝ) (n + 1)) ?_ rfl rfl (hint_unit n).1
        intro x hx
        simp only [mem_iff, set_Ioc, Set.mem_Ioc] at hx
        simp only [mem_iff, set_Icc, Set.mem_Icc]
        exact ⟨hx.1.le, hx.2⟩
      obtain ⟨hunit_I, hunit_lo, hunit_hi⟩ := hint_unit n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hI.2.2, heq]
      push_cast at ih ⊢
      constructor <;> linarith [ih.1, ih.2]
  constructor
  · intro hsum
    refine ⟨∑' n : ℕ, f n, fun N hN ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge N
    have hjoin : (Icc 0 (n : ℝ)).joins (Icc 0 N) (Ioc N (n : ℝ)) :=
      join_Icc_Ioc hN hn
    have hI := (hint_Icc n (Nat.cast_nonneg n)).join hjoin
    have hnonneg_tail : 0 ≤ integ f (Ioc N (n : ℝ)) := by
      apply hI.2.1.nonneg
      intro x hx
      simp only [mem_iff, set_Ioc, Set.mem_Ioc] at hx
      exact hnon x (by linarith)
    have hle_sum : integ f (Icc 0 (n : ℝ)) ≤ ∑ k ∈ Finset.range n, f k := (hsum_integ n).2
    have hsum_le : ∑ k ∈ Finset.range n, f k ≤ ∑' k : ℕ, f k :=
      hsum.sum_le_tsum (Finset.range n) (fun k _ ↦ hnon k (Nat.cast_nonneg k))
    linarith
  · rintro ⟨M, hM⟩
    apply summable_of_sum_range_le (fun n ↦ hnon n (Nat.cast_nonneg n)) (c := f 0 + M)
    intro n
    have h1 : ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range (n + 1), f k := by
      rw [Finset.sum_range_succ]
      linarith [hnon n (Nat.cast_nonneg n)]
    have h2 : ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h3 : ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) : ℝ) ≤ integ f (Icc 0 (n : ℝ)) :=
      (hsum_integ n).1
    have h4 : integ f (Icc 0 (n : ℝ)) ≤ M := hM n (Nat.cast_nonneg n)
    linarith

-- Exercise 11.6.2: Formulate a reasonable notion of a piecewise monotone function, and then
-- show that all bounded piecewise monotone functions are Riemann integrable.

/-- Exercise 11.6.4 (a) -/
example : ∃ (f:ℝ → ℝ), (∀ x ≥ 0, f x ≥ 0) ∧ Summable (fun n:ℕ ↦ f n) ∧ ¬ ∃ M, ∀ N ≥ 0, integ f (Icc 0 N) ≤ M := by
  -- [Exercise solution]
  classical
  let f : ℝ → ℝ := fun x ↦ if x = (⌊x⌋ : ℝ) then 0 else 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x _
    dsimp only [f]
    split_ifs <;> norm_num
  · have hzero : (fun n : ℕ ↦ f n) = fun _ : ℕ ↦ (0 : ℝ) := by
      ext n
      simp [f, Int.floor_natCast]
    rw [hzero]
    exact summable_zero
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hbdd : BddOn f (Icc 0 (N : ℝ)) := by
      use 1
      intro x _
      dsimp only [f]
      split_ifs <;> norm_num
    have hge : (N : ℝ) ≤ integ f (Icc 0 (N : ℝ)) := by
      apply le_csInf (integral_bound_upper_nonempty hbdd)
      rintro _ ⟨g, ⟨hmaj, hg⟩, rfl⟩
      obtain ⟨P, hP⟩ := hg
      dsimp only
      rw [PiecewiseConstantOn.integ_def hP, PiecewiseConstantWith.integ]
      have hlen : (N : ℝ) = ∑ J ∈ P.intervals, (1 : ℝ) * |J|ₗ := by
        simp only [one_mul]
        rw [Partition.sum_of_length (Icc 0 (N : ℝ)) P]
        simp [BoundedInterval.length]
      calc (N : ℝ)
          = ∑ J ∈ P.intervals, (1 : ℝ) * |J|ₗ := hlen
        _ ≤ ∑ J ∈ P.intervals, constant_value_on g (J : Set ℝ) * |J|ₗ := by
            apply Finset.sum_le_sum
            intro J hJ
            by_cases hJab : J.a < J.b
            · let m : ℤ := ⌊J.a⌋
              let y : ℝ := min ((J.a + J.b) / 2) ((J.a + ((m : ℝ) + 1)) / 2)
              have hm1 : J.a < (m : ℝ) + 1 := Int.lt_floor_add_one J.a
              have hm0 : (m : ℝ) ≤ J.a := Int.floor_le J.a
              have hy_gt : J.a < y := lt_min (by linarith) (by linarith)
              have hy_lt : y < J.b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hy_lt_m : y < (m : ℝ) + 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
              have hy_floor : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, hy_lt_m⟩
              have hy_ne : y ≠ (⌊y⌋ : ℝ) := by rw [hy_floor]; linarith
              have hyJ : y ∈ J := J.Ioo_subset y (by simp [mem_iff, hy_gt, hy_lt])
              have hyI : y ∈ Icc 0 (N : ℝ) := P.contains J hJ y hyJ
              have hfy : f y = 1 := by simp [f, hy_ne]
              have hgy : 1 ≤ g y := hfy ▸ hmaj y hyI
              have hconst : g y = constant_value_on g (J : Set ℝ) := (hP J hJ).eq hyJ
              rw [hconst] at hgy
              exact mul_le_mul_of_nonneg_right hgy (BoundedInterval.length_nonneg J)
            · have hlenJ : |J|ₗ = 0 := by
                simp only [BoundedInterval.length, max_eq_right_iff, sub_nonpos]
                exact not_lt.mp hJab
              simp [hlenJ]
    have hleM := hM (N : ℝ) (Nat.cast_nonneg N)
    linarith

/-- Exercise 11.6.4 (b) -/
example : ∃ (f:ℝ → ℝ), (∀ x ≥ 0, f x ≥ 0) ∧ ¬ Summable (fun n:ℕ ↦ f n) ∧ ∃ M, ∀ N ≥ 0, integ f (Icc 0 N) ≤ M := by
  -- [Exercise solution]
  classical
  let f : ℝ → ℝ := fun x ↦ if x = (⌊x⌋ : ℝ) then 1 else 0
  refine ⟨f, ?_, ?_, 0, ?_⟩
  · intro x _
    dsimp only [f]
    split_ifs <;> norm_num
  · have hone : (fun n : ℕ ↦ f n) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      simp [f, Int.floor_natCast]
    rw [hone]
    intro hsum
    have ht := hsum.tendsto_atTop_zero
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h1
  · have hpc : ∀ K : ℕ, ∃ _ : PiecewiseConstantOn f (Icc 0 (K : ℝ)), PiecewiseConstantOn.integ f (Icc 0 (K : ℝ)) = 0 := by
      intro K
      induction K with
      | zero =>
        simp only [Nat.cast_zero]
        have hsub : Subsingleton (Icc (0 : ℝ) 0 : Set ℝ) :=
          BoundedInterval.length_of_subsingleton.mpr (by simp [BoundedInterval.length])
        have hc : ConstantOn f (Icc (0 : ℝ) 0 : Set ℝ) := @ConstantOn.of_subsingleton f _ hsub
        refine ⟨hc.piecewiseConstantOn, ?_⟩
        rw [PiecewiseConstantOn.integ_const' hc]
        simp [BoundedInterval.length]
      | succ K ih =>
        obtain ⟨ih_pc, ih_int⟩ := ih
        have hIoo_zero : ∀ x ∈ (Ioo (K : ℝ) (K + 1) : Set ℝ), f x = 0 := by
          intro x hx
          simp only [set_Ioo, Set.mem_Ioo] at hx
          have hfl : ⌊x⌋ = (K : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2⟩
          have hne : x ≠ (⌊x⌋ : ℝ) := by rw [hfl]; norm_cast; linarith [hx.1]
          simp [f, hne]
        have hIoo_c : ConstantOn f (Ioo (K : ℝ) (K + 1) : Set ℝ) :=
          ConstantOn.of_const (c := 0) hIoo_zero
        have hIoo_pc : PiecewiseConstantOn f (Ioo (K : ℝ) (K + 1)) := hIoo_c.piecewiseConstantOn
        have hIoo_int : PiecewiseConstantOn.integ f (Ioo (K : ℝ) (K + 1)) = 0 := by
          rw [PiecewiseConstantOn.integ_congr hIoo_zero, PiecewiseConstantOn.integ_const, zero_mul]
        have hsub_pt : Subsingleton (Icc ((K : ℝ) + 1) ((K : ℝ) + 1) : Set ℝ) :=
          BoundedInterval.length_of_subsingleton.mpr (by simp [BoundedInterval.length])
        have hpt_c : ConstantOn f (Icc ((K : ℝ) + 1) ((K : ℝ) + 1) : Set ℝ) := @ConstantOn.of_subsingleton f _ hsub_pt
        have hpt_pc : PiecewiseConstantOn f (Icc ((K : ℝ) + 1) ((K : ℝ) + 1)) := hpt_c.piecewiseConstantOn
        have hpt_int : PiecewiseConstantOn.integ f (Icc ((K : ℝ) + 1) ((K : ℝ) + 1)) = 0 := by
          rw [PiecewiseConstantOn.integ_const' hpt_c]
          simp [BoundedInterval.length]
        have hjoin1 : (Ioc (K : ℝ) (K + 1)).joins (Ioo (K : ℝ) (K + 1)) (Icc ((K : ℝ) + 1) ((K : ℝ) + 1)) :=
          join_Ioo_Icc (by linarith) le_rfl
        have hIoc_pc : PiecewiseConstantOn f (Ioc (K : ℝ) (K + 1)) :=
          (PiecewiseConstantOn.of_join hjoin1 f).mpr ⟨hIoo_pc, hpt_pc⟩
        have hIoc_int : PiecewiseConstantOn.integ f (Ioc (K : ℝ) (K + 1)) = 0 := by
          rw [PiecewiseConstantOn.integ_of_join hjoin1 hIoc_pc, hIoo_int, hpt_int, add_zero]
        have hjoin2 : (Icc 0 ((K + 1 : ℕ) : ℝ)).joins (Icc 0 (K : ℝ)) (Ioc (K : ℝ) (K + 1)) := by
          push_cast
          exact join_Icc_Ioc (Nat.cast_nonneg K) (by linarith)
        have hIcc_pc : PiecewiseConstantOn f (Icc 0 ((K + 1 : ℕ) : ℝ)) :=
          (PiecewiseConstantOn.of_join hjoin2 f).mpr ⟨ih_pc, hIoc_pc⟩
        refine ⟨hIcc_pc, ?_⟩
        rw [PiecewiseConstantOn.integ_of_join hjoin2 hIcc_pc, ih_int]
        rw [hIoc_int, add_zero]
    intro N hN
    let K : ℕ := ⌊N⌋₊ + 1
    have hNK : N ≤ (K : ℝ) := le_of_lt (by simpa [K] using Nat.lt_floor_add_one N)
    obtain ⟨hK_pc, hK_int⟩ := hpc K
    have hintK := integ_of_piecewise_const hK_pc
    have hjoin : (Icc 0 (K : ℝ)).joins (Icc 0 N) (Ioc N (K : ℝ)) := join_Icc_Ioc hN hNK
    have hj := hintK.1.join hjoin
    have hnonneg_tail : 0 ≤ integ f (Ioc N (K : ℝ)) := by
      apply hj.2.1.nonneg
      intro x _
      dsimp only [f]
      split_ifs <;> norm_num
    have hint_eq : integ f (Icc 0 (K : ℝ)) = 0 := by
      rw [hintK.2]
      exact hK_int
    linarith [hj.2.2]

end Chapter11
