import Mathlib.Tactic
import Analysis.Section_7_2
import Analysis.Section_7_3
import Analysis.Section_7_4
import Analysis.Section_8_1

/-!
# Analysis I, Section 8.2: Summation on infinite sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Absolute convergence and summation on countably infinite or general sets.
- Connections with Mathlib's {name}`Summable` and {name}`tsum`.
- The Riemann rearrangement theorem.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

After this section, the summation notation developed here will be deprecated in favor of Mathlib's API for {name}`Summable` and {name}`tsum`.

-/

namespace Chapter8
open Chapter7 Chapter7.Series Finset Function Filter

/-- Definition 8.2.1 (Series on countable sets).  Note that with this definition, functions defined
on finite sets will not be absolutely convergent; one should use {lit}`AbsConvergent'` instead for such
cases. -/
abbrev AbsConvergent {X:Type} (f: X → ℝ) : Prop := ∃ g: ℕ → X, Bijective g ∧ (f ∘ g: Series).absConverges

theorem AbsConvergent.mk {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hfg: (f ∘ g:Series).absConverges) : AbsConvergent f := by use g

open Classical in
/-- The definition has been chosen to give a sensible value when {name}`X` is finite, even though
{name}`AbsConvergent` is by definition false in this context. -/
noncomputable abbrev Sum {X:Type} (f: X → ℝ) : ℝ := if h: AbsConvergent f then (f ∘ h.choose:Series).sum else
  if _hX: Finite X then (∑ x ∈ @univ X (Fintype.ofFinite X), f x) else 0

theorem Sum.of_finite {X:Type} [hX:Finite X] (f:X → ℝ) : Sum f = ∑ x ∈ @Finset.univ X (Fintype.ofFinite X), f x := by
  have : ¬ AbsConvergent f := by
    by_contra!; obtain ⟨g, hg, _⟩ := this
    rw [←hg.finite_iff, ←not_infinite_iff_finite] at hX; apply hX; infer_instance
  simp [Sum, this, hX]

theorem AbsConvergent.comp {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hf: AbsConvergent f) : (f ∘ g:Series).absConverges := by
  obtain ⟨g', hbij, hconv⟩ := hf
  obtain ⟨g'_inv, hleft, hright⟩ := bijective_iff_has_inverse.mp hbij
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  convert (absConverges_of_permute hconv hG).1 using 4 with n
  simp [hright (g n.toNat)]

theorem Sum.eq {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hfg: (f ∘ g:Series).absConverges) : (f ∘ g:Series).convergesTo (Sum f) := by
  have : AbsConvergent f := .mk h hfg
  simp [Sum, this]
  obtain ⟨hbij, hconv⟩ := this.choose_spec
  set g' := this.choose
  obtain ⟨g'_inv, hleft, hright⟩ := bijective_iff_has_inverse.mp hbij
  convert convergesTo_sum (converges_of_absConverges hfg) using 1
  . rfl
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  convert (absConverges_of_permute hconv hG).2 using 4 with _ n
  . rfl
  by_cases hn : n ≥ 0 <;> simp [hn, hright (g n.toNat)]

theorem Sum.of_comp {X Y:Type} {f:X → ℝ} (h: AbsConvergent f) {g: Y → X} (hbij: Bijective g) : AbsConvergent (f ∘ g) ∧ Sum f = Sum (f ∘ g) := by
  obtain ⟨g', hbij', hconv'⟩ := h
  obtain ⟨g_inv, hleft, hright⟩ := bijective_iff_has_inverse.mp hbij
  have hbij_g_inv_g' : Bijective (g_inv ∘ g') := .comp ⟨hright.injective, hleft.surjective⟩ hbij'
  have hident : (f ∘ g) ∘ g_inv ∘ g' = f ∘ g' := by ext n; simp [hright (g' n)]
  refine ⟨ ⟨ g_inv ∘ g', ⟨ hbij_g_inv_g', by convert hconv'; exact congrFun hident _ ⟩ ⟩, ?_ ⟩
  have h := eq (f := f ∘ g) hbij_g_inv_g' (by convert hconv'; exact congrFun hident _)
  rw [hident] at h
  solve_by_elim [convergesTo_uniq, eq]

@[simp]
theorem Finset.Icc_eq_cast (N:ℕ) : Icc 0 (N:ℤ) = map Nat.castEmbedding (.Icc 0 N) := by
  ext n; simp; constructor
  . intro ⟨ hn, _ ⟩; lift n to ℕ using hn; use n; simp_all
  rintro ⟨ _, ⟨ _, rfl ⟩ ⟩; simp_all

theorem Finset.Icc_empty {N:ℤ} (h: ¬ N ≥ 0) : Icc 0 N = ∅ := by
  ext; simp; intros; contrapose! h; linarith

/-- Theorem 8.2.2, preliminary version.  The arguments here are rearranged slightly from the text. -/
theorem sum_of_sum_of_AbsConvergent_nonneg {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) (hpos: ∀ n m, 0 ≤ f (n, m)) :
  (∀ n, ((fun m ↦ f (n, m)):Series).converges) ∧
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set L := Sum f
  set a : ℕ → Series := fun n ↦ ((fun m ↦ f (n, m)):Series)
  have hLpos : 0 ≤ L := by
    simp [L, Sum, hf]; apply sum_of_nonneg; intro n; by_cases h: n ≥ 0 <;> simp [h]; grind
  have hfinsum (X: Finset (ℕ × ℕ)) : ∑ p ∈ X, f p ≤ L := by
    -- [Exercise solution]
    obtain ⟨g, hg, hfg⟩ := hf
    have hL_conv : (f ∘ g : Series).convergesTo L := Sum.eq hg hfg
    have hfg_conv : (f ∘ g : Series).converges := converges_of_convergesTo hL_conv
    have hfg_sum : (f ∘ g : Series).sum = L := sum_of_converges hL_conv
    have hfg_nonneg : (f ∘ g : Series).nonneg := by
      intro n
      by_cases hn : n ≥ 0 <;> simp [hn, hpos]
    set Y : Finset ℕ := X.preimage g (Set.injOn_of_injective hg.1)
    set N : ℕ := Y.sup id
    have hXY : ∑ p ∈ X, f p = ∑ n ∈ Y, f (g n) := by
      symm
      apply Finset.sum_preimage g X (Set.injOn_of_injective hg.1) f
      intro p _ hnp
      exact absurd (hg.2 p) hnp
    calc
      ∑ p ∈ X, f p = ∑ n ∈ Y, f (g n) := hXY
      _ ≤ ∑ n ∈ Iic N, f (g n) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_Iic]
          exact Finset.le_sup (f := id) hn
        · intro n _ _
          exact hpos (g n).1 (g n).2
      _ = (f ∘ g : Series).partial N := by
        simp only [Series.partial, Finset.Icc_eq_cast]
        symm
        rw [Finset.sum_map]
        apply Finset.sum_congr
        · ext n
          simp
        · intro n _
          simp
      _ ≤ (f ∘ g : Series).sum := partial_le_sum_of_nonneg hfg_nonneg hfg_conv N
      _ = L := hfg_sum
  have hfinsum' (n M:ℕ) : (a n).partial M ≤ L := by
    simp [a, Series.partial, Finset.Icc_eq_cast]
    convert_to ∑ x ∈ .map (Embedding.sectR n ℕ) (.Icc 0 M), f x ≤ L
    . simp
    solve_by_elim
  have hnon (n:ℕ) : (a n).nonneg := by
    simp [a, nonneg]; intro m; split_ifs <;> simp [hpos]
  have hconv (n:ℕ) : (a n).converges := by
    rw [converges_of_nonneg_iff (hnon n)]
    use L; intro N; by_cases h: N ≥ 0
    . lift N to ℕ using h; solve_by_elim
    rw [partial_of_lt (by simp [a]; linarith)]; simp [hLpos]
  have (N M:ℤ) : ∑ n ∈ Icc 0 N, (a n.toNat).partial M ≤ L := by
    by_cases hN : N ≥ 0; swap
    . simp [Finset.Icc_empty hN, hLpos]
    lift N to ℕ using hN
    by_cases hM : M ≥ 0; swap
    . convert hLpos; unfold Series.partial
      apply sum_eq_zero; intro n _
      simp [a, Finset.Icc_empty hM]
    lift M to ℕ using hM
    convert_to ∑ x ∈ (Icc 0 N) ×ˢ (.Icc 0 M), f x ≤ L
    . simp [a, sum_product, Series.partial]
    solve_by_elim
  replace (N:ℤ) : ∑ n ∈ Icc 0 N, (a n.toNat).sum ≤ L := by
    apply le_of_tendsto' (x := .atTop) (tendsto_finsetSum _ _) (this N)
    solve_by_elim [convergesTo_sum]
  replace (N:ℤ) : (fun n ↦ (a n).sum:Series).partial N ≤ L := by
    convert this N with n hn; simp_all
  have hnon' : (fun n ↦ (a n).sum:Series).nonneg := by
    intro n; simp; split_ifs
    . exact sum_of_nonneg (hnon n.toNat)
    simp
  have hconv' : (fun n ↦ (a n).sum:Series).converges := by
    rw [converges_of_nonneg_iff hnon']; use L
  replace : (fun n ↦ (a n).sum:Series).sum ≤ L := le_of_tendsto' (convergesTo_sum hconv') this
  replace : (fun n ↦ (a n).sum:Series).sum = L := by
    apply le_antisymm this (le_of_forall_sub_le _); intro ε hε
    replace : ∃ X, ∑ p ∈ X, f p ≥ L - ε := by
      -- [Exercise solution]
      obtain ⟨g, hg, hfg⟩ := hf
      have hL_conv : (f ∘ g : Series).convergesTo L := Sum.eq hg hfg
      rw [Series.convergesTo, Metric.tendsto_atTop] at hL_conv
      obtain ⟨N₀, hN₀⟩ := hL_conv ε hε
      set N : ℤ := max N₀ 0
      have hN_ge : N ≥ N₀ := le_max_left N₀ 0
      have hN_nonneg : N ≥ 0 := le_max_right N₀ 0
      have hdist : |(f ∘ g : Series).partial N - L| < ε := by
        simpa [Real.dist_eq] using hN₀ N hN_ge
      have hpart_ge : (f ∘ g : Series).partial N ≥ L - ε := by
        linarith [neg_lt_of_abs_lt hdist]
      set X : Finset (ℕ × ℕ) := (Icc 0 N.toNat).image g
      refine ⟨X, ?_⟩
      have hsum_eq : ∑ p ∈ X, f p = (f ∘ g : Series).partial N := by
        rw [Finset.sum_image (Set.injOn_of_injective hg.1)]
        simp only [Series.partial]
        rw [← Int.toNat_of_nonneg hN_nonneg, Finset.Icc_eq_cast, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro n _
        simp
      rw [hsum_eq]
      exact hpart_ge
    obtain ⟨X, hX⟩ := this
    have : ∃ N, ∃ M, X ⊆ (Icc 0 N) ×ˢ (Icc 0 M) := by
      -- [Exercise solution]
      use (X.image Prod.fst).sup id, (X.image Prod.snd).sup id
      intro p hp
      simp only [mem_product, mem_Icc, Nat.zero_le, true_and]
      constructor
      · exact Finset.le_sup (f := id) (mem_image_of_mem Prod.fst hp)
      · exact Finset.le_sup (f := id) (mem_image_of_mem Prod.snd hp)
    obtain ⟨N, M, hX'⟩ := this
    calc
      _ ≤ ∑ p ∈ X, f p := hX
      _ ≤ ∑ p ∈ (Icc 0 N) ×ˢ (Icc 0 M), f p := sum_le_sum_of_subset_of_nonneg hX' (by solve_by_elim)
      _ = ∑ n ∈ Icc 0 N, ∑ m ∈ Icc 0 M, f (n, m) := sum_product _ _ _
      _ ≤ ∑ n ∈ Icc 0 N, (a n).sum := by
        apply sum_le_sum; intro n _
        convert partial_le_sum_of_nonneg (hnon n) (hconv n) M
        simp [a, Series.partial]
      _ = (fun n ↦ (a n).sum:Series).partial N := by simp [Series.partial]
      _ ≤ _ := partial_le_sum_of_nonneg hnon' hconv' _
  simp [a, hconv, ← this, Series.convergesTo_sum hconv']

/-- Theorem 8.2.2, second version -/
theorem sum_of_sum_of_AbsConvergent {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (∀ n, ((fun m ↦ f (n, m)):Series).absConverges) ∧
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set fplus := max f 0
  set fminus := max (-f) 0
  have hfplus_nonneg : ∀ n m, 0 ≤ fplus (n, m) := by intro n m; simp [fplus]
  have hfminus_nonneg : ∀ n m, 0 ≤ fminus (n, m) := by intro n m; simp [fminus]
  have hdiff : f = fplus - fminus := by
    -- [Exercise solution]
    ext p
    simp only [fplus, fminus, Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
    rcases le_total (f p) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hfplus_conv : AbsConvergent fplus := by
    -- [Exercise solution]
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨g, hg, ?_⟩
    apply (Series.converges_of_le (s := (fplus ∘ g : Series)) (t := (f ∘ g : Series).abs) rfl _ hfg).1
    intro n hn
    simp only [hn, ↓reduceIte, Function.comp_apply, fplus, Pi.sup_apply, Pi.zero_apply]
    have hnonneg : 0 ≤ (f (g n.toNat) ⊔ 0) := le_sup_right
    rw [abs_of_nonneg hnonneg]
    exact sup_le (le_abs_self _) (abs_nonneg _)
  have hfminus_conv : AbsConvergent fminus := by
    -- [Exercise solution]
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨g, hg, ?_⟩
    apply (Series.converges_of_le (s := (fminus ∘ g : Series)) (t := (f ∘ g : Series).abs) rfl _ hfg).1
    intro n hn
    simp only [hn, ↓reduceIte, Function.comp_apply, fminus, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
    have hnonneg : 0 ≤ (-f (g n.toNat) ⊔ 0) := le_sup_right
    rw [abs_of_nonneg hnonneg]
    exact sup_le (neg_le_abs _) (abs_nonneg _)
  obtain ⟨hfplus_conv', hfplus_sum⟩ := sum_of_sum_of_AbsConvergent_nonneg hfplus_conv hfplus_nonneg
  obtain ⟨hfminus_conv', hfminus_sum⟩ := sum_of_sum_of_AbsConvergent_nonneg hfminus_conv hfminus_nonneg
  constructor
  . intro n
    -- [Exercise solution]
    have hsum_conv := (Series.add (hfplus_conv' n) (hfminus_conv' n)).1
    rw [Series.add_coe (fun m ↦ fplus (n, m)) (fun m ↦ fminus (n, m))] at hsum_conv
    convert hsum_conv using 1
    ext k
    · rfl
    · by_cases hk : k ≥ 0
      · simp only [hk, ↓reduceIte]
        change |f (n, k.toNat)| = fplus (n, k.toNat) + fminus (n, k.toNat)
        simp only [fplus, fminus, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
        rcases le_total (f (n, k.toNat)) 0 with h | h
        · rw [abs_of_nonpos h, sup_eq_right.mpr h, sup_eq_left.mpr (by linarith)]
          ring
        · rw [abs_of_nonneg h, sup_eq_left.mpr h, sup_eq_right.mpr (by linarith)]
          ring
      · simp [hk]
  convert convergesTo.sub hfplus_sum hfminus_sum using 1
  . -- encountered surprising difficulty with definitional equivalence here
    simp [hdiff]
    change (fun n ↦ ((fun m ↦ (fplus - fminus) (n, m)):Series).sum:Series) =
      (fun n ↦ ((fun m ↦ fplus (n, m)):Series).sum:Series)
      - (fun n ↦ ((fun m ↦ (fminus) (n, m)):Series).sum:Series)
    convert_to (fun n ↦ ((fun m ↦ (fplus - fminus) (n, m)):Series).sum:Series) =
      (((fun n ↦ ((fun m ↦ fplus (n, m)):Series).sum) - (fun n ↦ ((fun m ↦ (fminus) (n, m)):Series).sum):ℕ → ℝ):Series)
    . exact sub_coe (fun n ↦ ((fun m ↦ fplus (n, m)):Series).sum) (fun n ↦ ((fun m ↦ fminus (n, m)):Series).sum)
    rcongr _ n; simp
    convert (sub _ _).2 with m; rfl
    split_ifs with h <;> simp [h, HSub.hSub, Sub.sub]
    . solve_by_elim
    convert hfminus_conv' n.toNat
  have ⟨ g, hg, _ ⟩ := hf
  have h1 := Sum.eq hg (hf.comp hg)
  have hplus := Sum.eq hg (hfplus_conv.comp hg)
  have hminus := Sum.eq hg (hfminus_conv.comp hg)
  apply convergesTo_uniq h1 _
  convert (convergesTo.sub hplus hminus) using 3 with n
  . rfl
  change _ = (if n ≥ 0 then (fplus ∘ g) n.toNat else 0) - (if n ≥ 0 then (fminus ∘ g) n.toNat else 0)
  split_ifs with h <;> simp [hdiff]

/-- Theorem 8.2.2, third version -/
theorem sum_of_sum_of_AbsConvergent' {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (∀ m, ((fun n ↦ f (n, m)):Series).absConverges) ∧
  (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set π: ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1)
  have hπ: Bijective π := Involutive.bijective (congrFun rfl)
  have ⟨ g, hg, hconv ⟩ := hf
  convert sum_of_sum_of_AbsConvergent (f := f ∘ π) _ using 2
  . rfl
  . rfl
  . exact (Sum.of_comp hf hπ).2
  refine ⟨ _, hπ.comp hg, ?_ ⟩
  convert hconv using 2
  rfl

/-- Theorem 8.2.2, fourth version -/
theorem sum_comm {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).sum = (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).sum := by
  simp [sum_of_converges (sum_of_sum_of_AbsConvergent hf).2,
        sum_of_converges (sum_of_sum_of_AbsConvergent' hf).2]

/-- Lemma 8.2.3 / Exercise 8.2.1 -/
theorem AbsConvergent.iff {X:Type} (hX:CountablyInfinite X) (f : X → ℝ) :
  AbsConvergent f ↔ BddAbove ( (fun A ↦ ∑ x ∈ A, |f x|) '' .univ ) := by
    -- [Exercise solution]
    constructor
    · intro hf
      obtain ⟨g, hg, hconv⟩ := hf
      have hnonneg : (f ∘ g : Series).abs.nonneg := by
        intro n
        by_cases hn : n ≥ 0 <;> simp [hn]
      obtain ⟨M, hM⟩ := (Series.converges_of_nonneg_iff hnonneg).mp hconv
      rw [bddAbove_def]
      refine ⟨M, ?_⟩
      rintro _ ⟨A, _, rfl⟩
      set B : Finset ℕ := A.preimage g (Set.injOn_of_injective hg.1)
      set N : ℕ := B.sup id
      have hAB : ∑ x ∈ A, |f x| = ∑ n ∈ B, |f (g n)| := by
        symm
        apply Finset.sum_preimage g A (Set.injOn_of_injective hg.1) (fun x ↦ |f x|)
        intro x _ hnx
        exact absurd (hg.2 x) hnx
      calc
        ∑ x ∈ A, |f x| = ∑ n ∈ B, |f (g n)| := hAB
        _ ≤ ∑ n ∈ Iic N, |f (g n)| := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [mem_Iic]
            exact Finset.le_sup (f := id) hn
          · intro n _ _
            exact abs_nonneg _
        _ = (f ∘ g : Series).abs.partial N := by
          simp only [Series.partial, Finset.Icc_eq_cast]
          symm
          rw [Finset.sum_map]
          apply Finset.sum_congr
          · ext n
            simp
          · intro n _
            simp
        _ ≤ M := hM N
    · intro hf
      simp [bddAbove_def] at hf
      obtain ⟨L, hL⟩ := hf
      have ⟨g, hg⟩ := hX.symm
      refine ⟨g, hg, ?_⟩
      unfold absConverges
      rw [converges_of_nonneg_iff]
      · use L
        intro N
        by_cases hN : N ≥ 0
        · lift N to ℕ using hN
          set g' := Embedding.mk g hg.1
          convert hL (map g' (Icc 0 N))
          simp [Series.partial]
          rfl
        · convert hL ∅
          simp
          apply partial_of_lt
          grind
      · simp [nonneg]
        intro n
        by_cases h : n ≥ 0 <;> simp [h]

abbrev AbsConvergent' {X:Type} (f: X → ℝ) : Prop := BddAbove ( (fun A ↦ ∑ x ∈ A, |f x|) '' .univ )

theorem AbsConvergent'.of_finite {X:Type} [Finite X] (f:X → ℝ) : AbsConvergent' f := by
  have _ := Fintype.ofFinite X
  simp [bddAbove_def]; use ∑ x, |f x|; intro A; apply Finset.sum_le_univ_sum_of_nonneg; simp

/-- Not in textbook, but should have been included. -/
theorem AbsConvergent'.of_countable {X:Type} (hX:CountablyInfinite X) {f:X → ℝ} :
  AbsConvergent' f ↔ AbsConvergent f := by
  constructor
  . intro hf; simp [bddAbove_def] at hf; obtain ⟨L, hL⟩ := hf
    have ⟨ g, hg ⟩ := hX.symm; refine ⟨ g, hg, ?_ ⟩
    unfold absConverges; rw [converges_of_nonneg_iff]
    . use L; intro N; by_cases hN: N ≥ 0
      . lift N to ℕ using hN
        set g':= Embedding.mk g hg.1
        convert hL (map g' (Icc 0 N))
        simp [Series.partial]; rfl
      convert hL ∅
      simp; apply partial_of_lt; grind
    simp [nonneg]
    intro n; by_cases h: n ≥ 0 <;> simp [h]
  intro hf; rwa [AbsConvergent.iff hX f] at hf

/-- Lemma 8.2.5 / Exercise 8.2.2 -/
theorem AbsConvergent'.countable_supp {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) :
  AtMostCountable { x | f x ≠ 0 } := by
    -- [Exercise solution]
    rw [AtMostCountable.iff]
    unfold AbsConvergent' at hf
    rw [bddAbove_def] at hf
    obtain ⟨L, hL⟩ := hf
    have hL_nonneg : 0 ≤ L := by
      have := hL 0 ⟨∅, by simp⟩
      exact this
    let S : ℕ → Set X := fun n ↦ { x | 1 / ((n : ℝ) + 1) ≤ |f x| }
    have hS_finite : ∀ n : ℕ, (S n).Finite := by
      intro n
      by_contra hinf
      have : Infinite (S n) := Set.infinite_coe_iff.mpr hinf
      set K : ℕ := Nat.floor (L * ((n : ℝ) + 1)) + 1
      obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq (S n) K
      set A : Finset X := B.map (Embedding.subtype _)
      have hA_card : A.card = K := by simp [A, hB]
      have hsum_ge : (K : ℝ) / ((n : ℝ) + 1) ≤ ∑ x ∈ A, |f x| := by
        calc
          (K : ℝ) / ((n : ℝ) + 1) = ∑ _ ∈ A, (1 / ((n : ℝ) + 1)) := by
            rw [Finset.sum_const, hA_card, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ x ∈ A, |f x| := by
            apply Finset.sum_le_sum
            intro x hx
            simp only [A, Finset.mem_map, Embedding.coe_subtype, Subtype.exists] at hx
            obtain ⟨y, hy, _, rfl⟩ := hx
            exact hy
      have hsum_le : ∑ x ∈ A, |f x| ≤ L := hL _ ⟨A, trivial, rfl⟩
      have hK_le : (K : ℝ) ≤ L * ((n : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact (div_le_iff₀ hpos).mp (hsum_ge.trans hsum_le)
      have hK_gt : L * ((n : ℝ) + 1) < (K : ℝ) := by
        simp only [K, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      linarith
    have hsupp_eq : { x | f x ≠ 0 } = ⋃ n : ℕ, S n := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      constructor
      · intro hx
        have hpos : 0 < |f x| := abs_pos.mpr hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, ?_⟩
        exact le_of_lt hn
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact abs_pos.mp (lt_of_lt_of_le hpos hn)
    have hcount_set : ({ x | f x ≠ 0 } : Set X).Countable := by
      rw [hsupp_eq]
      exact Set.countable_iUnion (fun n ↦ (hS_finite n).countable)
    exact hcount_set.to_subtype

/-- Compare with Mathlib's {name}`Summable.subtype` -/
theorem AbsConvergent'.subtype {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) (A: Set X) :
  AbsConvergent' (fun x:A ↦ f x) := by
  apply BddAbove.mono _ hf
  intro z hz; simp at *; obtain ⟨A, hA⟩ := hz
  use A.map (Embedding.subtype _); simp [hA]

/-- A generalized sum.  Note that this will give junk values if {name}`f` is not {name}`AbsConvergent'`. -/
noncomputable abbrev Sum' {X:Type} (f: X → ℝ) : ℝ := Sum (fun x : { x | f x ≠ 0 } ↦ f x)

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_finsupp {X:Type} {f:X → ℝ} {A: Finset X} (h: ∀ x ∉ A, f x = 0) : Sum' f = ∑ x ∈ A, f x := by
  unfold Sum'
  set E := { x | f x ≠ 0 }
  have hE : E ⊆ A := by intro _; simp [E]; grind
  have hfin : Finite E := Finite.Set.subset _ hE
  set E' := E.toFinite.toFinset
  rw [Sum.of_finite (fun x:E ↦ f x), ←E'.sum_subtype (by simp [E'])]
  replace hE : E' ⊆ A := by aesop
  apply sum_subset hE; aesop

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_countable_supp {X:Type} {f:X → ℝ} {A: Set X} (hA: CountablyInfinite A)
  (hfA : ∀ x ∉ A, f x = 0) (hconv: AbsConvergent' f):
  AbsConvergent' (fun x:A ↦ f x) ∧ Sum' f = Sum (fun x:A ↦ f x) := by
  -- We can adapt the proof of `AbsConvergent'.of_countable` to establish absolute convergence on A.
  have hconv' : AbsConvergent (fun x:A ↦ f x) :=
    (AbsConvergent'.of_countable hA).mp (hconv.subtype A)
  rw [AbsConvergent'.of_countable hA]
  refine ⟨ hconv', ?_ ⟩
  set E := { x | f x ≠ 0 }
  -- The main challenge here is to relate a sum on E with a sum on A.  First, we show containment.
  have hE : E ⊆ A := by intro _; simp [E]; by_contra!; aesop
  -- Now, we map A back to the natural numbers, thus identifying E with a subset E' of ℕ.
  obtain ⟨g, hg⟩ := hA.symm
  have hsum := Sum.eq hg (hconv'.comp hg)
  set E' := { n | ↑(g n) ∈ E }
  set ι : E' → E := fun ⟨ n, hn ⟩ ↦ ⟨ g n, by aesop ⟩
  have hι: Bijective ι := by
    constructor
    . intro ⟨ _, _ ⟩ ⟨ _, _ ⟩ h; simp [ι, E', Subtype.val_inj] at *; exact hg.1 h
    . intro ⟨ x, hx ⟩; obtain ⟨n, hn⟩ := hg.2 ⟨ _, hE hx ⟩; use ⟨ n, by aesop ⟩; grind
  -- The cases of infinite and finite E' are handled separately.
  obtain hE' | hE' := Nat.atMostCountable_subset E'
  . --   use Nat.monotone_enum_of_infinite to enumerate E'
    --   show the partial sums of E' are a subsequence of the partial sums of A
    set hinf : Infinite E' := hE'.toInfinite
    obtain ⟨a, ha_bij, ha_mono⟩ := (Nat.monotone_enum_of_infinite E').exists
    have : atTop.Tendsto (Nat.cast ∘ Subtype.val ∘ a: ℕ → ℤ) atTop := by
      apply tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop _)
      intro _ _ hnm; simp [ha_mono hnm]
    apply tendsto_nhds_unique  _ (hsum.comp this)
    have hconv'' : AbsConvergent (fun x:E ↦ f x) := by
      rw [←AbsConvergent'.of_countable]
      . exact hconv.subtype E
      apply (CountablyInfinite.equiv _).mp hE'; use ι
    replace := Sum.eq (hι.comp ha_bij) (hconv''.comp (hι.comp ha_bij))
    convert this.comp tendsto_natCast_atTop_atTop using 1; ext N
    simp [Series.partial, ι]
    calc
      _ = ∑ x ∈ .image (Subtype.val ∘ a) (.Icc 0 N), f ↑(g x) := by
        symm; apply sum_subset
        . intro m hm; simp at hm ⊢; obtain ⟨ n, hn, rfl ⟩ := hm
          simp [ha_mono.monotone hn]
        intro x hx hx'; simp at hx hx'; contrapose! hx'
        obtain ⟨n, hn⟩ := (hι.comp ha_bij).2 ⟨ g x, hx' ⟩
        simp [ι, Subtype.val_inj] at hn
        apply hg.1 at hn; subst hn
        use n; simpa [ha_mono.le_iff_le] using hx
      _ = _ := by
        apply sum_image
        intro _ _ _ _ h; simp [Subtype.val_inj] at h; exact ha_bij.1 h
  -- When E' is finite, we show that all sufficiently large partial sums of A are equal to
  -- the sum of E'.
  let hEfin : Finite E := hι.finite_iff.mp hE'
  let hE'fintype : Fintype E' := .ofFinite _
  let hEfintype : Fintype E := .ofFinite _
  apply convergesTo_uniq _ hsum
  simp [Sum.of_finite, Series.convergesTo]
  apply tendsto_nhds_of_eventually_eq
  have hE'bound : BddAbove E' := Set.Finite.bddAbove hE'
  rw [bddAbove_def] at hE'bound; obtain ⟨N, hN⟩ := hE'bound
  rw [eventually_atTop]
  use N; intro N' hN'
  lift N' to ℕ using (LE.le.trans (by positivity) hN')
  simp [Series.partial] at hN' ⊢
  calc
    _ = ∑ n ∈ E', f (g n) := by
      symm; apply sum_subset
      . intro x hx; simp at *; linarith [hN _ hx]
      intro _ _ hx'; simpa [E',E] using hx'
    _ = ∑ n:E', f (g n) := by convert (sum_set_coe _).symm
    _ = ∑ n, f (ι n) := sum_congr rfl (by grind)
    _ = _ := hι.sum_comp (g := fun x ↦ f x)

/-- Connection with Mathlib's {name}`Summable` property. Some version of this might be suitable
    for Mathlib? -/
theorem AbsConvergent'.iff_Summable {X:Type} (f:X → ℝ) : AbsConvergent' f ↔ Summable f := by
  simp [←summable_abs_iff, AbsConvergent']
  simp [summable_iff_vanishing_norm]
  classical
  constructor
  . intro h ε hε
    set s := Set.range fun A ↦ ∑ x ∈ A, |f x|
    have hnon : s.Nonempty := by simp [s]; use 0, ∅; simp
    have : (sSup s)-ε < sSup s := by linarith
    simp [lt_csSup_iff h hnon,s] at this; obtain ⟨S, hS⟩ := this
    use S; intro T hT
    rw [abs_of_nonneg (by positivity)]
    have : ∑ x ∈ T, |f x| + ∑ x ∈ S, |f x| ≤ sSup s := by
      apply le_csSup h
      simp [s]; exact ⟨ T ∪ S, sum_union hT ⟩
    linarith
  intro h; obtain ⟨S, hS⟩ := h 1 (by norm_num)
  rw [bddAbove_def]
  use ∑ x ∈ S, |f x| + 1; simp; intro T
  calc
    _ = ∑ x ∈ (T ∩ S), |f x| + ∑ x ∈ (T \ S), |f x| := (sum_inter_add_sum_sdiff _ _ _).symm
    _ ≤ _ := by
      gcongr
      . exact inter_subset_right
      apply le_of_lt (lt_of_abs_lt (hS _ disjoint_sdiff_self_left))

/-- Maybe suitable for porting to Mathlib? -/
theorem Filter.Eventually.int_natCast_atTop (p: ℤ → Prop) :
  (∀ᶠ n in .atTop, p n) ↔ ∀ᶠ n:ℕ in .atTop, p ↑n := by
  refine ⟨ Eventually.natCast_atTop, ?_ ⟩
  simp [eventually_atTop]
  intro N hN; use N; intro n hn
  lift n to ℕ using (by omega)
  simp at hn; solve_by_elim

theorem Filter.Tendsto.int_natCast_atTop {R:Type} (f: ℤ → R) (l: Filter R) :
atTop.Tendsto f l ↔ atTop.Tendsto (f ∘ Nat.cast) l := by
  simp [tendsto_iff_eventually]
  peel with p h
  simp [←eventually_atTop]
  convert Eventually.int_natCast_atTop _


/-- Connection with Mathlib's {name}`tsum` (or {kw (of := «termΣ'_,_»)}`Σ'`) operation -/
theorem Sum'.eq_tsum {X:Type} (f:X → ℝ) (h: AbsConvergent' f) :
  Sum' f = ∑' x, f x := by
  set E := {x | f x ≠ 0}
  obtain hE | hE := h.countable_supp
  . simp [Sum']
    obtain ⟨g, hg⟩ := hE.symm
    have : ((f ∘ Subtype.val) ∘ g:Series).absConverges := by
      apply AbsConvergent.comp hg
      rw [←AbsConvergent'.of_countable hE]
      exact h.subtype E
    replace this := Sum.eq hg this
    convert convergesTo_uniq this _ using 1
    · rfl
    · replace : ∑' x, f x = ∑' n, f (g n) := calc
        _ = ∑' x:E, f x := by
          exact (tsum_subtype_eq_of_support_subset (fun x hx => hx)).symm
        _ = _ := (Equiv.tsum_eq (Equiv.ofBijective _ hg) _).symm
      rw [this]
      unfold convergesTo; rw [Filter.Tendsto.int_natCast_atTop]
      convert (Summable.tendsto_sum_tsum_nat ?_).comp (tendsto_add_atTop_nat 1) with n
      . ext N; simp [Series.partial, Nat.range_succ_eq_Icc_zero]
      rw [AbsConvergent'.iff_Summable] at h
      exact h.comp_injective (i := Subtype.val ∘ g) (Subtype.val_injective.comp hg.1)
  rw [of_finsupp (A := E.toFinite.toFinset)]; symm; apply tsum_eq_sum
  all_goals simp [E]


/-- Proposition 8.2.6 (a) (Absolutely convergent series laws) / Exercise 8.2.3 -/
theorem Sum'.add {X:Type} {f g:X → ℝ} (hf: AbsConvergent' f) (hg: AbsConvergent' g) :
  AbsConvergent' (f+g) ∧ Sum' (f + g) = Sum' f + Sum' g := by
  -- [Exercise solution]
  rw [AbsConvergent'.iff_Summable] at hf hg
  have hfg : AbsConvergent' (f + g) := (AbsConvergent'.iff_Summable _).mpr (hf.add hg)
  refine ⟨hfg, ?_⟩
  rw [Sum'.eq_tsum _ hfg,
      Sum'.eq_tsum _ ((AbsConvergent'.iff_Summable _).mpr hf),
      Sum'.eq_tsum _ ((AbsConvergent'.iff_Summable _).mpr hg)]
  exact hf.tsum_add hg

/-- Proposition 8.2.6 (b) (Absolutely convergent series laws) / Exercise 8.2.3 -/
theorem Sum'.smul {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) (c: ℝ) :
  AbsConvergent' (c • f) ∧ Sum' (c • f) = c * Sum' f := by
  -- [Exercise solution]
  rw [AbsConvergent'.iff_Summable] at hf
  have hcf : AbsConvergent' (c • f) := (AbsConvergent'.iff_Summable _).mpr (hf.const_smul c)
  refine ⟨hcf, ?_⟩
  rw [Sum'.eq_tsum _ hcf,
      Sum'.eq_tsum _ ((AbsConvergent'.iff_Summable _).mpr hf)]
  exact hf.tsum_const_smul c

/-- This law is not explicitly stated in Proposition 8.2.6, but follows easily from parts (a) and (b). -/
theorem Sum'.sub {X:Type} {f g:X → ℝ} (hf: AbsConvergent' f) (hg: AbsConvergent' g) :
  AbsConvergent' (f-g) ∧ Sum' (f - g) = Sum' f - Sum' g := by
  convert add hf (smul hg (-1)).1 using 2
  . simp; abel
  . congr; simp; abel
  rw [(smul hg (-1)).2]; ring

/-- Proposition 8.2.6 (c) (Absolutely convergent series laws) / Exercise 8.2.3.  The first
    part of this proposition has been moved to {lean}`AbsConvergent'.subtype`. -/
theorem Sum'.of_disjoint_union {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) {X₁ X₂ : Set X} (hdisj: Disjoint X₁ X₂):
  Sum' (fun x: (X₁ ∪ X₂: Set X) ↦ f x) = Sum' (fun x : X₁ ↦ f x) + Sum' (fun x : X₂ ↦ f x) := by
  -- [Exercise solution]
  have h1 : AbsConvergent' (fun x : X₁ ↦ f x) := hf.subtype X₁
  have h2 : AbsConvergent' (fun x : X₂ ↦ f x) := hf.subtype X₂
  have h12 : AbsConvergent' (fun x : (X₁ ∪ X₂ : Set X) ↦ f x) := hf.subtype (X₁ ∪ X₂)
  rw [Sum'.eq_tsum _ h12, Sum'.eq_tsum _ h1, Sum'.eq_tsum _ h2]
  rw [AbsConvergent'.iff_Summable] at h1 h2
  exact Summable.tsum_union_of_disjoint hdisj h1 h2

/-- This technical claim, the analogue of {name}`tsum_univ`, is required due to the way Mathlib handles
    sets. -/
theorem Sum'.of_univ {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) :
  Sum' (fun x: (.univ : Set X) ↦ f x) = Sum' f := by
  -- [Exercise solution]
  rw [Sum'.eq_tsum _ (hf.subtype .univ), Sum'.eq_tsum _ hf]
  exact tsum_univ f

theorem Sum'.of_comp {X Y:Type} {f:X → ℝ} (hf: AbsConvergent' f) {φ: Y → X}
  (hφ: Function.Bijective φ) :
  AbsConvergent' (f ∘ φ) ∧ Sum' f = Sum' (f ∘ φ) := by
  -- [Exercise solution]
  let e : Y ≃ X := Equiv.ofBijective φ hφ
  rw [AbsConvergent'.iff_Summable] at hf
  have hcomp : Summable (f ∘ φ) := (Equiv.summable_iff e).mpr hf
  have hcomp' : AbsConvergent' (f ∘ φ) := (AbsConvergent'.iff_Summable _).mpr hcomp
  refine ⟨hcomp', ?_⟩
  rw [Sum'.eq_tsum _ ((AbsConvergent'.iff_Summable _).mpr hf), Sum'.eq_tsum _ hcomp']
  exact (Equiv.tsum_eq e f).symm

/-- Lemma 8.2.7 / Exercise 8.2.4 -/
theorem divergent_parts_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges) :
  ¬ AbsConvergent (fun n : {n | a n ≥ 0} ↦ a n) ∧ ¬ AbsConvergent (fun n : {n | a n < 0} ↦ a n)
  := by
  -- [Exercise solution]
  constructor
  · intro hplus
    obtain ⟨g, hg, hconv⟩ := hplus
    have hcount : CountablyInfinite {n | a n ≥ 0} := EqualCard.symm ⟨g, hg⟩
    have hbdd : AbsConvergent' (fun n : {n | a n ≥ 0} ↦ a n) :=
      (AbsConvergent'.of_countable hcount).mpr ⟨g, hg, hconv⟩
    unfold AbsConvergent' at hbdd
    rw [bddAbove_def] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    set a_plus : ℕ → ℝ := fun n ↦ max (a n) 0
    have ha_plus_nonneg : (a_plus : Series).nonneg := by
      intro n
      by_cases hn : n ≥ 0 <;> simp [hn, a_plus]
    have ha_plus_conv : (a_plus : Series).converges := by
      rw [converges_of_nonneg_iff ha_plus_nonneg]
      use M
      intro N
      by_cases hN : N ≥ 0
      · lift N to ℕ using hN
        set B : Finset {n | a n ≥ 0} := (Iic N).subtype (fun n ↦ a n ≥ 0)
        have hsum_eq : (a_plus : Series).partial N = ∑ x ∈ B, |a x.1| := by
          simp only [Series.partial, sum_eq_sum _ (by positivity : (N : ℤ) ≥ 0), Int.toNat_natCast]
          have hsub : ∑ x ∈ B, |a x.1| = ∑ n ∈ (Iic N).filter (fun n ↦ a n ≥ 0), |a n| := by
            convert Finset.sum_subtype_eq_sum_filter (fun n ↦ |a n|)
          rw [hsub, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          by_cases hn : a n ≥ 0
          · simp [a_plus, hn, abs_of_nonneg hn]
          · simp [a_plus, hn, le_of_not_ge hn]
        rw [hsum_eq]
        exact hM _ ⟨B, trivial, rfl⟩
      · rw [partial_of_lt (by simp; linarith)]
        have hM0 : 0 ≤ M := by
          have := hM 0 ⟨∅, by simp⟩
          exact this
        exact hM0
    have hcomb : ((2 : ℝ) • (a_plus : Series) - (a : Series)).converges :=
      (Series.sub (Series.smul ha_plus_conv).1 ha).1
    rw [Series.smul_coe a_plus 2, Series.sub_coe (fun n ↦ 2 * a_plus n) a] at hcomb
    apply ha'
    unfold absConverges
    convert hcomb using 1
    ext n
    · rfl
    · by_cases hn : n ≥ 0
      · simp only [hn, ↓reduceIte]
        change |a n.toNat| = (2 : ℝ) * a_plus n.toNat - a n.toNat
        simp only [a_plus]
        rcases le_total (a n.toNat) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_right h]
          ring
        · rw [abs_of_nonneg h, max_eq_left h]
          ring
      · simp [hn]
  · intro hminus
    obtain ⟨g, hg, hconv⟩ := hminus
    have hcount : CountablyInfinite {n | a n < 0} := EqualCard.symm ⟨g, hg⟩
    have hbdd : AbsConvergent' (fun n : {n | a n < 0} ↦ a n) :=
      (AbsConvergent'.of_countable hcount).mpr ⟨g, hg, hconv⟩
    unfold AbsConvergent' at hbdd
    rw [bddAbove_def] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    set a_minus : ℕ → ℝ := fun n ↦ max (-a n) 0
    have ha_minus_nonneg : (a_minus : Series).nonneg := by
      intro n
      by_cases hn : n ≥ 0 <;> simp [hn, a_minus]
    have ha_minus_conv : (a_minus : Series).converges := by
      rw [converges_of_nonneg_iff ha_minus_nonneg]
      use M
      intro N
      by_cases hN : N ≥ 0
      · lift N to ℕ using hN
        set B : Finset {n | a n < 0} := (Iic N).subtype (fun n ↦ a n < 0)
        have hsum_eq : (a_minus : Series).partial N = ∑ x ∈ B, |a x.1| := by
          simp only [Series.partial, sum_eq_sum _ (by positivity : (N : ℤ) ≥ 0), Int.toNat_natCast]
          have hsub : ∑ x ∈ B, |a x.1| = ∑ n ∈ (Iic N).filter (fun n ↦ a n < 0), |a n| := by
            convert Finset.sum_subtype_eq_sum_filter (fun n ↦ |a n|)
          rw [hsub, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          by_cases hn : a n < 0
          · simp [a_minus, hn, abs_of_neg hn, le_of_lt hn]
          · have hn' : 0 ≤ a n := not_lt.mp hn
            simp [a_minus, hn']
        rw [hsum_eq]
        exact hM _ ⟨B, trivial, rfl⟩
      · rw [partial_of_lt (by simp; linarith)]
        have hM0 : 0 ≤ M := by
          have := hM 0 ⟨∅, by simp⟩
          exact this
        exact hM0
    have hcomb : ((2 : ℝ) • (a_minus : Series) + (a : Series)).converges :=
      (Series.add (Series.smul ha_minus_conv).1 ha).1
    rw [Series.smul_coe a_minus 2, Series.add_coe (fun n ↦ 2 * a_minus n) a] at hcomb
    apply ha'
    unfold absConverges
    convert hcomb using 1
    ext n
    · rfl
    · by_cases hn : n ≥ 0
      · simp only [hn, ↓reduceIte]
        change |a n.toNat| = (2 : ℝ) * a_minus n.toNat + a n.toNat
        simp only [a_minus]
        rcases le_total (a n.toNat) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_left (by linarith)]
          ring
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]
          ring
      · simp [hn]

/-- Theorem 8.2.8 (Riemann rearrangement theorem) / Exercise 8.2.5 -/
theorem permute_convergesTo_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges) (L:ℝ) :
  ∃ f : ℕ → ℕ, Bijective f ∧ (a ∘ f:Series).convergesTo L
  := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨h1, h2⟩ := divergent_parts_of_divergent ha ha'
  set A_plus := { n | a n ≥ 0 }
  set A_minus := {n | a n < 0 }
  have hdisj : Disjoint A_plus A_minus := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext; simp [A_plus, A_minus]
  have hunion : A_plus ∪ A_minus = .univ := by
    ext; simp [A_plus, A_minus]; grind
  have hA_plus_inf : Infinite A_plus := by
    -- [Exercise solution]
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hbdd : BddAbove A_plus := Set.Finite.bddAbove hfin
    obtain ⟨N₀, hN₀⟩ := hbdd
    have htail : ((a : Series).from (0 + (N₀ + 1))).converges :=
      (Series.converges_from (a : Series) (N₀ + 1)).mp ha
    have hneg : ((-1 : ℝ) • ((a : Series).from (0 + (N₀ + 1)))).converges :=
      (Series.smul htail).1
    apply ha'
    unfold absConverges
    rw [Series.converges_from _ (N₀ + 1)]
    convert hneg using 1
    ext n
    · rfl
    · by_cases hn : n ≥ (0 : ℤ) + ((N₀ + 1 : ℕ) : ℤ)
      · have hn_gt : n.toNat > N₀ := by omega
        have hnot : n.toNat ∉ A_plus := fun hmem ↦ by linarith [hN₀ hmem]
        simp only [A_plus, Set.mem_ofPred_eq, not_le] at hnot
        dsimp [Series.from, Series.mk', Series.abs, HSMul.hSMul, SMul.smul]
        split_ifs <;> try omega
        rw [abs_of_neg hnot]
        ring
      · dsimp [Series.from, Series.mk', Series.abs, HSMul.hSMul, SMul.smul]
        split_ifs <;> try omega
        rfl
  have hA_minus_inf : Infinite A_minus := by
    -- [Exercise solution]
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hbdd : BddAbove A_minus := Set.Finite.bddAbove hfin
    obtain ⟨N₀, hN₀⟩ := hbdd
    have htail : ((a : Series).from (0 + (N₀ + 1))).converges :=
      (Series.converges_from (a : Series) (N₀ + 1)).mp ha
    apply ha'
    unfold absConverges
    rw [Series.converges_from _ (N₀ + 1)]
    convert htail using 1
    ext n
    · rfl
    · by_cases hn : n ≥ (0 : ℤ) + ((N₀ + 1 : ℕ) : ℤ)
      · have hn_gt : n.toNat > N₀ := by omega
        have hnot : n.toNat ∉ A_minus := fun hmem ↦ by linarith [hN₀ hmem]
        simp only [A_minus, Set.mem_ofPred_eq, not_lt] at hnot
        dsimp [Series.from, Series.mk', Series.abs]
        split_ifs <;> try omega
        exact abs_of_nonneg hnot
      · dsimp [Series.from, Series.mk', Series.abs]
        split_ifs <;> try omega
        rfl
  obtain ⟨ a_plus, ha_plus_bij, ha_plus_mono ⟩ := (Nat.monotone_enum_of_infinite A_plus).exists
  obtain ⟨ a_minus, ha_minus_bij, ha_minus_mono ⟩ := (Nat.monotone_enum_of_infinite A_minus).exists
  let F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ :=
    fun j n' ↦ if ∑ i:Fin j, a (n' i (by simp)) < L then
      Nat.min { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i (by simp) }
    else
      Nat.min { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i (by simp) }
  let n' : ℕ → ℕ := Nat.strongRec F
  have hn' (j:ℕ) : n' j = if ∑ i:Fin j, a (n' i) < L then
      Nat.min { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }
    else
      Nat.min { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }
    := Nat.strongRec.eq_def _ j
  have hn'_plus_inf (j:ℕ) : Infinite { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i } := by
    -- [Exercise solution]
    have heq : { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i } = A_plus \ Set.range (fun i:Fin j ↦ n' i) := by
      ext n
      simp [Set.mem_sdiff, Set.mem_range, eq_comm]
    rw [heq]
    exact Set.infinite_coe_iff.mpr ((Set.infinite_coe_iff.mp hA_plus_inf).sdiff (Set.finite_range _))
  have hn'_minus_inf (j:ℕ) : Infinite { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i } := by
    -- [Exercise solution]
    have heq : { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i } = A_minus \ Set.range (fun i:Fin j ↦ n' i) := by
      ext n
      simp [Set.mem_sdiff, Set.mem_range, eq_comm]
    rw [heq]
    exact Set.infinite_coe_iff.mpr ((Set.infinite_coe_iff.mp hA_minus_inf).sdiff (Set.finite_range _))
  have hn'_inj : Injective n' := by
    -- [Exercise solution]
    have hlt_ne : ∀ j (i : Fin j), n' j ≠ n' i := by
      intro j i
      by_cases h : ∑ k:Fin j, a (n' k) < L
      · have hne : { n ∈ A_plus | ∀ k:Fin j, n ≠ n' k }.Nonempty := Set.Nonempty.of_subtype
        have hmem := (Nat.min_spec hne).1
        rw [hn' j]
        simp only [h, ↓reduceIte]
        exact hmem.2 i
      · have hne : { n ∈ A_minus | ∀ k:Fin j, n ≠ n' k }.Nonempty := Set.Nonempty.of_subtype
        have hmem := (Nat.min_spec hne).1
        rw [hn' j]
        simp only [h, ↓reduceIte]
        exact hmem.2 i
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij.symm (hlt_ne j ⟨i, h⟩)
    · rfl
    · exact absurd hij (hlt_ne i ⟨j, h⟩)
  have h_case_I : Infinite { j | ∑ i:Fin j, a (n' i) < L } := by
    -- [Exercise solution]
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J, ∑ i:Fin j, a (n' i) ≥ L := by
      rcases (Set.finite_coe_iff.mp hfin).bddAbove with ⟨J₀, hJ₀⟩
      refine ⟨J₀ + 1, fun j hj ↦ ?_⟩
      by_contra hlt
      simp only [not_le] at hlt
      have : j ≤ J₀ := hJ₀ hlt
      omega
    have hmem_minus : ∀ j ≥ J, n' j ∈ A_minus := by
      intro j hj
      have hge : ¬ (∑ i:Fin j, a (n' i) < L) := not_lt.mpr (hJ j hj)
      have hne : { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
      rw [hn' j]
      simp only [hge, ↓reduceIte]
      exact (Nat.min_spec hne).1.1
    have hrange_minus : ∀ x ∈ A_minus, ∃ j, n' j = x := by
      intro x hx
      by_contra hx_not
      have hle : ∀ j ≥ J, n' j ≤ x := by
        intro j hj
        have hge : ¬ (∑ i:Fin j, a (n' i) < L) := not_lt.mpr (hJ j hj)
        have hne : { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
        rw [hn' j]
        simp only [hge, ↓reduceIte]
        apply (Nat.min_spec hne).2
        refine ⟨hx, fun i hi ↦ hx_not ⟨i, hi.symm⟩⟩
      set B : Finset ℕ := (Icc J (J + x + 1)).image n'
      have hB_card : B.card = x + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, Nat.card_Icc]
        omega
      have hB_sub : B ⊆ Iic x := by
        intro y hy
        simp only [B, Finset.mem_image, Finset.mem_Icc] at hy
        obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j hj1)
      have := Finset.card_le_card hB_sub
      rw [hB_card, Nat.card_Iic] at this
      omega
    have hcount : CountablyInfinite A_minus := Nat.countable_of_infinite A_minus
    apply h2
    rw [AbsConvergent.iff hcount, bddAbove_def]
    set C : ℝ := ∑ y ∈ (Finset.range J).image n', |a y| + (∑ i:Fin J, a (n' i) - L)
    refine ⟨C, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    set S_fin : Finset ℕ := S.map (Embedding.subtype _)
    have hS_eq : ∑ x ∈ S, |a x.1| = ∑ y ∈ S_fin, |a y| := by simp [S_fin]
    have hK_ex : ∃ K ≥ J, ∀ y ∈ S_fin, ∃ j < K, n' j = y := by
      have hex : ∀ y ∈ S_fin, ∃ j, n' j = y := by
        intro y hy
        simp only [S_fin, Finset.mem_map, Embedding.coe_subtype, Subtype.exists] at hy
        obtain ⟨z, hz, _, rfl⟩ := hy
        exact hrange_minus z hz
      choose f hf using hex
      set K := max J (S_fin.attach.sup (fun y ↦ f y.1 y.2) + 1)
      refine ⟨K, le_max_left _ _, fun y hy ↦ ⟨f y hy, ?_, hf y hy⟩⟩
      have hle : f y hy ≤ S_fin.attach.sup (fun y ↦ f y.1 y.2) :=
        Finset.le_sup (f := fun y : {y // y ∈ S_fin} ↦ f y.1 y.2) (Finset.mem_attach S_fin ⟨y, hy⟩)
      omega
    obtain ⟨K, hJK, hK⟩ := hK_ex
    set S₁ : Finset ℕ := S_fin.filter (fun y ↦ y ∈ (Finset.range J).image n')
    set S₂ : Finset ℕ := S_fin \ S₁
    have hS₁_le : ∑ y ∈ S₁, |a y| ≤ ∑ y ∈ (Finset.range J).image n', |a y| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro y _ _; exact abs_nonneg _
    have hS₂_sub : S₂ ⊆ (Finset.Ico J K).image n' := by
      intro y hy
      simp only [S₂, Finset.mem_sdiff, S₁, Finset.mem_filter] at hy
      obtain ⟨hy_in, hy_not⟩ := hy
      obtain ⟨j, hjK, rfl⟩ := hK y hy_in
      have hjJ : J ≤ j := by
        by_contra hlt
        exact hy_not ⟨hy_in, Finset.mem_image_of_mem n' (Finset.mem_range.mpr (not_le.mp hlt))⟩
      exact Finset.mem_image_of_mem n' (Finset.mem_Ico.mpr ⟨hjJ, hjK⟩)
    have hS₂_le : ∑ y ∈ S₂, |a y| ≤ ∑ i:Fin J, a (n' i) - L := by
      calc
        ∑ y ∈ S₂, |a y| ≤ ∑ y ∈ (Finset.Ico J K).image n', |a y| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub
          intro y _ _; exact abs_nonneg _
        _ = ∑ j ∈ Finset.Ico J K, |a (n' j)| := Finset.sum_image (Set.injOn_of_injective hn'_inj)
        _ = ∑ j ∈ Finset.Ico J K, (- a (n' j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hmem : n' j ∈ A_minus := hmem_minus j (Finset.mem_Ico.mp hj).1
          simp only [A_minus, Set.mem_ofPred_eq] at hmem
          exact abs_of_neg hmem
        _ = ∑ i ∈ Finset.range J, a (n' i) - ∑ i ∈ Finset.range K, a (n' i) := by
          rw [Finset.sum_neg_distrib]
          have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ a (n' i)) hJK
          linarith
        _ = ∑ i:Fin J, a (n' i) - ∑ i:Fin K, a (n' i) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ a (n' i)) J,
            Fin.sum_univ_eq_sum_range (fun i ↦ a (n' i)) K]
        _ ≤ ∑ i:Fin J, a (n' i) - L := by
          linarith [hJ K hJK]
    have hsplit_S : ∑ y ∈ S_fin, |a y| = ∑ y ∈ S₁, |a y| + ∑ y ∈ S₂, |a y| := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, S₁, Finset.mem_filter]
      tauto
    dsimp
    rw [hS_eq, hsplit_S]
    linarith
  have h_case_II : Infinite { j | ∑ i:Fin j, a (n' i) ≥ L } := by
    -- [Exercise solution]
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J, ∑ i:Fin j, a (n' i) < L := by
      rcases (Set.finite_coe_iff.mp hfin).bddAbove with ⟨J₀, hJ₀⟩
      refine ⟨J₀ + 1, fun j hj ↦ ?_⟩
      by_contra hge
      simp only [not_lt] at hge
      have : j ≤ J₀ := hJ₀ hge
      omega
    have hmem_plus : ∀ j ≥ J, n' j ∈ A_plus := by
      intro j hj
      have hlt : ∑ i:Fin j, a (n' i) < L := hJ j hj
      have hne : { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
      rw [hn' j]
      simp only [hlt, ↓reduceIte]
      exact (Nat.min_spec hne).1.1
    have hrange_plus : ∀ x ∈ A_plus, ∃ j, n' j = x := by
      intro x hx
      by_contra hx_not
      have hle : ∀ j ≥ J, n' j ≤ x := by
        intro j hj
        have hlt : ∑ i:Fin j, a (n' i) < L := hJ j hj
        have hne : { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
        rw [hn' j]
        simp only [hlt, ↓reduceIte]
        apply (Nat.min_spec hne).2
        refine ⟨hx, fun i hi ↦ hx_not ⟨i, hi.symm⟩⟩
      set B : Finset ℕ := (Icc J (J + x + 1)).image n'
      have hB_card : B.card = x + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, Nat.card_Icc]
        omega
      have hB_sub : B ⊆ Iic x := by
        intro y hy
        simp only [B, Finset.mem_image, Finset.mem_Icc] at hy
        obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j hj1)
      have := Finset.card_le_card hB_sub
      rw [hB_card, Nat.card_Iic] at this
      omega
    have hcount : CountablyInfinite A_plus := Nat.countable_of_infinite A_plus
    apply h1
    rw [AbsConvergent.iff hcount, bddAbove_def]
    set C : ℝ := ∑ y ∈ (Finset.range J).image n', |a y| + (L - ∑ i:Fin J, a (n' i))
    refine ⟨C, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    set S_fin : Finset ℕ := S.map (Embedding.subtype _)
    have hS_eq : ∑ x ∈ S, |a x.1| = ∑ y ∈ S_fin, |a y| := by simp [S_fin]
    have hK_ex : ∃ K ≥ J, ∀ y ∈ S_fin, ∃ j < K, n' j = y := by
      have hex : ∀ y ∈ S_fin, ∃ j, n' j = y := by
        intro y hy
        simp only [S_fin, Finset.mem_map, Embedding.coe_subtype, Subtype.exists] at hy
        obtain ⟨z, hz, _, rfl⟩ := hy
        exact hrange_plus z hz
      choose f hf using hex
      set K := max J (S_fin.attach.sup (fun y ↦ f y.1 y.2) + 1)
      refine ⟨K, le_max_left _ _, fun y hy ↦ ⟨f y hy, ?_, hf y hy⟩⟩
      have hle : f y hy ≤ S_fin.attach.sup (fun y ↦ f y.1 y.2) :=
        Finset.le_sup (f := fun y : {y // y ∈ S_fin} ↦ f y.1 y.2) (Finset.mem_attach S_fin ⟨y, hy⟩)
      omega
    obtain ⟨K, hJK, hK⟩ := hK_ex
    set S₁ : Finset ℕ := S_fin.filter (fun y ↦ y ∈ (Finset.range J).image n')
    set S₂ : Finset ℕ := S_fin \ S₁
    have hS₁_le : ∑ y ∈ S₁, |a y| ≤ ∑ y ∈ (Finset.range J).image n', |a y| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro y _ _; exact abs_nonneg _
    have hS₂_sub : S₂ ⊆ (Finset.Ico J K).image n' := by
      intro y hy
      simp only [S₂, Finset.mem_sdiff, S₁, Finset.mem_filter] at hy
      obtain ⟨hy_in, hy_not⟩ := hy
      obtain ⟨j, hjK, rfl⟩ := hK y hy_in
      have hjJ : J ≤ j := by
        by_contra hlt
        exact hy_not ⟨hy_in, Finset.mem_image_of_mem n' (Finset.mem_range.mpr (not_le.mp hlt))⟩
      exact Finset.mem_image_of_mem n' (Finset.mem_Ico.mpr ⟨hjJ, hjK⟩)
    have hS₂_le : ∑ y ∈ S₂, |a y| ≤ L - ∑ i:Fin J, a (n' i) := by
      calc
        ∑ y ∈ S₂, |a y| ≤ ∑ y ∈ (Finset.Ico J K).image n', |a y| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub
          intro y _ _; exact abs_nonneg _
        _ = ∑ j ∈ Finset.Ico J K, |a (n' j)| := Finset.sum_image (Set.injOn_of_injective hn'_inj)
        _ = ∑ j ∈ Finset.Ico J K, a (n' j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hmem : n' j ∈ A_plus := hmem_plus j (Finset.mem_Ico.mp hj).1
          simp only [A_plus, Set.mem_ofPred_eq] at hmem
          exact abs_of_nonneg hmem
        _ = ∑ i ∈ Finset.range K, a (n' i) - ∑ i ∈ Finset.range J, a (n' i) := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ a (n' i)) hJK
          linarith
        _ = ∑ i:Fin K, a (n' i) - ∑ i:Fin J, a (n' i) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ a (n' i)) K,
            Fin.sum_univ_eq_sum_range (fun i ↦ a (n' i)) J]
        _ ≤ L - ∑ i:Fin J, a (n' i) := by
          linarith [hJ K hJK]
    have hsplit_S : ∑ y ∈ S_fin, |a y| = ∑ y ∈ S₁, |a y| + ∑ y ∈ S₂, |a y| := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, S₁, Finset.mem_filter]
      tauto
    dsimp
    rw [hS_eq, hsplit_S]
    linarith
  have hn'_surj : Surjective n' := by
    -- [Exercise solution]
    intro m
    by_contra hm_not
    have hm_union : m ∈ A_plus ∨ m ∈ A_minus := by
      have : m ∈ A_plus ∪ A_minus := by rw [hunion]; trivial
      exact this
    rcases hm_union with hm | hm
    · have hle : ∀ j ∈ { j | ∑ i:Fin j, a (n' i) < L }, n' j ≤ m := by
        intro j hj
        dsimp at hj
        have hne : { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
        rw [hn' j]
        simp only [hj, ↓reduceIte]
        apply (Nat.min_spec hne).2
        refine ⟨hm, fun i hi ↦ hm_not ⟨i, hi.symm⟩⟩
      obtain ⟨B, hB_sub, hB_card⟩ := (Set.infinite_coe_iff.mp h_case_I).exists_subset_card_eq (m + 2)
      have hB_im : B.image n' ⊆ Iic m := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨j, hjB, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j (hB_sub hjB))
      have hcard_eq : (B.image n').card = m + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, hB_card]
      have := Finset.card_le_card hB_im
      rw [hcard_eq, Nat.card_Iic] at this
      omega
    · have hle : ∀ j ∈ { j | ∑ i:Fin j, a (n' i) ≥ L }, n' j ≤ m := by
        intro j hj
        dsimp at hj
        have hge : ¬ (∑ i:Fin j, a (n' i) < L) := not_lt.mpr hj
        have hne : { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
        rw [hn' j]
        simp only [hge, ↓reduceIte]
        apply (Nat.min_spec hne).2
        refine ⟨hm, fun i hi ↦ hm_not ⟨i, hi.symm⟩⟩
      obtain ⟨B, hB_sub, hB_card⟩ := (Set.infinite_coe_iff.mp h_case_II).exists_subset_card_eq (m + 2)
      have hB_im : B.image n' ⊆ Iic m := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨j, hjB, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j (hB_sub hjB))
      have hcard_eq : (B.image n').card = m + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, hB_card]
      have := Finset.card_le_card hB_im
      rw [hcard_eq, Nat.card_Iic] at this
      omega
  have hconv : atTop.Tendsto (a ∘ n') (nhds 0) := by
    -- [Exercise solution]
    have ha_zero : atTop.Tendsto a (nhds 0) := by
      have hdecay := Series.decay_of_converges ha
      rw [Filter.Tendsto.int_natCast_atTop] at hdecay
      convert hdecay using 1
      ext n
      simp
    have hn'_atTop : atTop.Tendsto n' atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      set S : Finset ℕ := (Finset.range M).preimage n' (Set.injOn_of_injective hn'_inj)
      refine ⟨S.sup id + 1, fun j hj ↦ ?_⟩
      by_contra hlt
      simp only [not_le] at hlt
      have hjS : j ∈ S := Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)
      have hle : j ≤ S.sup id := Finset.le_sup (f := id) hjS
      omega
    exact ha_zero.comp hn'_atTop
  have hsum : (a ∘ n':Series).convergesTo L := by
    -- [Exercise solution]
    let S : ℕ → ℝ := fun j ↦ ∑ i:Fin j, a (n' i)
    have hS_succ : ∀ j : ℕ, S (j + 1) = S j + a (n' j) := by
      intro j
      simp only [S, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hS_partial : ∀ N : ℤ, N ≥ 0 → (a ∘ n' : Series).partial N = S (N.toNat + 1) := by
      intro N hN
      simp only [Series.partial, sum_eq_sum _ hN, S]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ a (n' i)) (N.toNat + 1), Nat.range_succ_eq_Iic]
      rfl
    rw [Series.convergesTo, Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hconv
    obtain ⟨J₀, hJ₀⟩ := hconv ε hε
    have h_ex_lt : ∃ j₀ ≥ J₀, S j₀ < L := by
      obtain ⟨j₀, hj₀⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp h_case_I) J₀
      exact ⟨j₀, le_of_lt hj₀.2, hj₀.1⟩
    obtain ⟨j₀, hj₀_ge, hj₀_lt⟩ := h_ex_lt
    have h_ex_ge : ∃ j₂ ≥ j₀, S j₂ ≥ L := by
      obtain ⟨j₂, hj₂⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp h_case_II) j₀
      exact ⟨j₂, le_of_lt hj₂.2, hj₂.1⟩
    classical
    have h_nat_ex : ∃ d : ℕ, S (j₀ + d) ≥ L := by
      obtain ⟨j₂, hj₂_ge, hj₂_geL⟩ := h_ex_ge
      refine ⟨j₂ - j₀, ?_⟩
      rwa [Nat.add_sub_cancel' hj₂_ge]
    set d₁ := Nat.find h_nat_ex
    have hd₁_spec : S (j₀ + d₁) ≥ L := Nat.find_spec h_nat_ex
    have hd₁_pos : d₁ > 0 := by
      by_contra hd0
      have : d₁ = 0 := Nat.eq_zero_of_not_pos hd0
      rw [this, add_zero] at hd₁_spec
      linarith
    have hprev_lt : S (j₀ + (d₁ - 1)) < L := by
      by_contra hge
      simp only [not_lt] at hge
      have := Nat.find_min h_nat_ex (by omega : d₁ - 1 < d₁)
      exact this hge
    set j₁ := j₀ + d₁
    have hj₁_ge : j₁ ≥ J₀ := by omega
    have hj₁_base : |S j₁ - L| < ε := by
      have hsucc : S j₁ = S (j₀ + (d₁ - 1)) + a (n' (j₀ + (d₁ - 1))) := by
        have : j₁ = j₀ + (d₁ - 1) + 1 := by omega
        rw [this, hS_succ]
      have ha_small : |a (n' (j₀ + (d₁ - 1)))| < ε := by
        simpa [Real.dist_eq] using hJ₀ (j₀ + (d₁ - 1)) (by omega)
      rw [abs_lt] at ha_small ⊢
      constructor <;> linarith
    have hind : ∀ d : ℕ, |S (j₁ + d) - L| < ε := by
      intro d
      induction d with
      | zero => simpa using hj₁_base
      | succ d ih =>
        rw [← add_assoc, hS_succ]
        have ha_small : |a (n' (j₁ + d))| < ε := by
          simpa [Real.dist_eq] using hJ₀ (j₁ + d) (by omega)
        rw [abs_lt] at ih ha_small ⊢
        by_cases hlt : S (j₁ + d) < L
        · have hne : { n ∈ A_plus | ∀ i:Fin (j₁ + d), n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
          have ha_nonneg : a (n' (j₁ + d)) ≥ 0 := by
            dsimp only [S] at hlt
            rw [hn' (j₁ + d)]
            simp only [hlt, ↓reduceIte]
            exact (Nat.min_spec hne).1.1
          constructor <;> linarith
        · have ha_neg : a (n' (j₁ + d)) < 0 := by
            have hne : { n ∈ A_minus | ∀ i:Fin (j₁ + d), n ≠ n' i }.Nonempty := Set.Nonempty.of_subtype
            dsimp only [S] at hlt
            rw [hn' (j₁ + d)]
            simp only [hlt, ↓reduceIte]
            exact (Nat.min_spec hne).1.1
          have hge : S (j₁ + d) ≥ L := not_lt.mp hlt
          constructor <;> linarith
    refine ⟨(j₁ : ℤ), fun N hN ↦ ?_⟩
    have hN0 : N ≥ 0 := by omega
    rw [Real.dist_eq, hS_partial N hN0]
    have hidx : N.toNat + 1 = j₁ + (N.toNat + 1 - j₁) := by omega
    rw [hidx]
    exact hind (N.toNat + 1 - j₁)
  use n'
  refine ⟨ ⟨ hn'_inj, hn'_surj ⟩, ?_ ⟩; convert hsum

/-- Exercise 8.2.6 -/
theorem permute_diverges_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges)  :
  ∃ f : ℕ → ℕ,  Bijective f ∧ atTop.Tendsto (fun N ↦ ((a ∘ f:Series).partial N : EReal)) (nhds ⊤) := by
  -- [Exercise solution]
  classical
  obtain ⟨h1, h2⟩ := divergent_parts_of_divergent ha ha'
  set A_plus := { n | a n ≥ 0 }
  set A_minus := { n | a n < 0 }
  have hunion : A_plus ∪ A_minus = .univ := by
    ext n; simp [A_plus, A_minus]; exact le_or_gt 0 (a n)
  have hA_plus_inf : Infinite A_plus := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨N₀, hN₀⟩ := Set.Finite.bddAbove hfin
    have htail : ((a : Series).from (0 + (N₀ + 1))).converges :=
      (Series.converges_from (a : Series) (N₀ + 1)).mp ha
    have hneg : ((-1 : ℝ) • ((a : Series).from (0 + (N₀ + 1)))).converges :=
      (Series.smul htail).1
    apply ha'
    unfold absConverges
    rw [Series.converges_from _ (N₀ + 1)]
    convert hneg using 1
    ext n
    · rfl
    · by_cases hn : n ≥ (0 : ℤ) + ((N₀ + 1 : ℕ) : ℤ)
      · have hn_gt : n.toNat > N₀ := by omega
        have hnot : n.toNat ∉ A_plus := fun hmem ↦ by linarith [hN₀ hmem]
        simp only [A_plus, Set.mem_ofPred_eq, not_le] at hnot
        dsimp [Series.from, Series.mk', Series.abs, HSMul.hSMul, SMul.smul]
        split_ifs <;> try omega
        rw [abs_of_neg hnot]
        ring
      · dsimp [Series.from, Series.mk', Series.abs, HSMul.hSMul, SMul.smul]
        split_ifs <;> try omega
        rfl
  have hA_minus_inf : Infinite A_minus := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨N₀, hN₀⟩ := Set.Finite.bddAbove hfin
    have htail : ((a : Series).from (0 + (N₀ + 1))).converges :=
      (Series.converges_from (a : Series) (N₀ + 1)).mp ha
    apply ha'
    unfold absConverges
    rw [Series.converges_from _ (N₀ + 1)]
    convert htail using 1
    ext n
    · rfl
    · by_cases hn : n ≥ (0 : ℤ) + ((N₀ + 1 : ℕ) : ℤ)
      · have hn_gt : n.toNat > N₀ := by omega
        have hnot : n.toNat ∉ A_minus := fun hmem ↦ by linarith [hN₀ hmem]
        simp only [A_minus, Set.mem_ofPred_eq, not_lt] at hnot
        dsimp [Series.from, Series.mk', Series.abs]
        split_ifs <;> try omega
        exact abs_of_nonneg hnot
      · dsimp [Series.from, Series.mk', Series.abs]
        split_ifs <;> try omega
        rfl
  let step : (Finset ℕ × ℝ × ℕ) → ℕ × (Finset ℕ × ℝ × ℕ) := fun s ↦
    if s.2.1 < (s.2.2 : ℝ) then
      let m := Nat.min { n ∈ A_plus | n ∉ s.1 }
      (m, (insert m s.1, s.2.1 + a m, s.2.2))
    else
      let m := Nat.min { n ∈ A_minus | n ∉ s.1 }
      (m, (insert m s.1, s.2.1 + a m, s.2.2 + 1))
  let state : ℕ → Finset ℕ × ℝ × ℕ := Nat.rec (∅, 0, 1) (fun _ s ↦ (step s).2)
  let n' : ℕ → ℕ := fun j ↦ (step (state j)).1
  have hstate_succ (j : ℕ) : state (j + 1) = (step (state j)).2 := rfl
  have hused (j : ℕ) : (state j).1 = (Finset.range j).image n' := by
    induction j with
    | zero => simp [state]
    | succ j ih =>
      rw [hstate_succ, Finset.range_add_one, Finset.image_insert, ← ih]
      dsimp [n', step]
      split_ifs <;> rfl
  have hsum_eq (j : ℕ) : (state j).2.1 = ∑ i ∈ Finset.range j, a (n' i) := by
    induction j with
    | zero => simp [state]
    | succ j ih =>
      rw [hstate_succ, Finset.sum_range_succ, ← ih]
      dsimp [n', step]
      split_ifs <;> rfl
  have hplus_ne (s : Finset ℕ) : { n ∈ A_plus | n ∉ s }.Nonempty := by
    have hinf : ({ n ∈ A_plus | n ∉ s } : Set ℕ).Infinite := by
      have heq : { n ∈ A_plus | n ∉ s } = A_plus \ (s : Set ℕ) := rfl
      rw [heq]
      exact (Set.infinite_coe_iff.mp hA_plus_inf).sdiff s.finite_toSet
    exact hinf.nonempty
  have hminus_ne (s : Finset ℕ) : { n ∈ A_minus | n ∉ s }.Nonempty := by
    have hinf : ({ n ∈ A_minus | n ∉ s } : Set ℕ).Infinite := by
      have heq : { n ∈ A_minus | n ∉ s } = A_minus \ (s : Set ℕ) := rfl
      rw [heq]
      exact (Set.infinite_coe_iff.mp hA_minus_inf).sdiff s.finite_toSet
    exact hinf.nonempty
  have hnotmem (j : ℕ) : n' j ∉ (state j).1 := by
    dsimp [n', step]
    split_ifs
    · exact (Nat.min_spec (hplus_ne (state j).1)).1.2
    · exact (Nat.min_spec (hminus_ne (state j).1)).1.2
  have hn'_inj : Injective n' := by
    have hlt_ne : ∀ i j, i < j → n' i ≠ n' j := by
      intro i j hij hEq
      have hmem : n' i ∈ (state j).1 := by
        rw [hused j]
        exact Finset.mem_image_of_mem n' (Finset.mem_range.mpr hij)
      rw [hEq] at hmem
      exact hnotmem j hmem
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt_ne i j h)
    · rfl
    · exact absurd hij.symm (hlt_ne j i h)
  have htarget_mono : Monotone (fun j ↦ (state j).2.2) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [hstate_succ]
    dsimp [step]
    split_ifs <;> dsimp <;> omega
  have h_else_inf : ({ j | ¬ ((state j).2.1 < ((state j).2.2 : ℝ)) } : Set ℕ).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J, (state j).2.1 < ((state j).2.2 : ℝ) := by
      rcases hfin.bddAbove with ⟨J₀, hJ₀⟩
      refine ⟨J₀ + 1, fun j hj ↦ ?_⟩
      by_contra hnot
      have : j ≤ J₀ := hJ₀ hnot
      omega
    have htarget_const : ∀ j ≥ J, (state j).2.2 = (state J).2.2 := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, hstate_succ]
        dsimp [step]
        simp only [hJ (J + d) (by omega), ↓reduceIte]
        exact ih (by omega)
    have hmem_plus : ∀ j ≥ J, n' j ∈ A_plus := by
      intro j hj
      dsimp [n', step]
      simp only [hJ j hj, ↓reduceIte]
      exact (Nat.min_spec (hplus_ne (state j).1)).1.1
    have hrange_plus : ∀ x ∈ A_plus, ∃ j, n' j = x := by
      intro x hx
      by_contra hx_not
      have hle : ∀ j ≥ J, n' j ≤ x := by
        intro j hj
        dsimp [n', step]
        simp only [hJ j hj, ↓reduceIte]
        apply (Nat.min_spec (hplus_ne (state j).1)).2
        refine ⟨hx, fun hmem ↦ ?_⟩
        rw [hused j] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        exact hx_not ⟨i, hi⟩
      set B : Finset ℕ := (Icc J (J + x + 1)).image n'
      have hB_card : B.card = x + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, Nat.card_Icc]; omega
      have hB_sub : B ⊆ Iic x := by
        intro y hy
        simp only [B, Finset.mem_image, Finset.mem_Icc] at hy
        obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j hj1)
      have := Finset.card_le_card hB_sub
      rw [hB_card, Nat.card_Iic] at this
      omega
    have hcount : CountablyInfinite A_plus := Nat.countable_of_infinite A_plus
    apply h1
    rw [AbsConvergent.iff hcount, bddAbove_def]
    set T : ℝ := ((state J).2.2 : ℝ)
    set C : ℝ := ∑ y ∈ (Finset.range J).image n', |a y| + (T - ∑ i ∈ Finset.range J, a (n' i))
    refine ⟨C, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    set S_fin : Finset ℕ := S.map (Embedding.subtype _)
    have hS_eq : ∑ x ∈ S, |a x.1| = ∑ y ∈ S_fin, |a y| := by simp [S_fin]
    have hK_ex : ∃ K ≥ J, ∀ y ∈ S_fin, ∃ j < K, n' j = y := by
      have hex : ∀ y ∈ S_fin, ∃ j, n' j = y := by
        intro y hy
        simp only [S_fin, Finset.mem_map, Embedding.coe_subtype, Subtype.exists] at hy
        obtain ⟨z, hz, _, rfl⟩ := hy
        exact hrange_plus z hz
      choose f hf using hex
      set K := max J (S_fin.attach.sup (fun y ↦ f y.1 y.2) + 1)
      refine ⟨K, le_max_left _ _, fun y hy ↦ ⟨f y hy, ?_, hf y hy⟩⟩
      have hle : f y hy ≤ S_fin.attach.sup (fun y ↦ f y.1 y.2) :=
        Finset.le_sup (f := fun y : {y // y ∈ S_fin} ↦ f y.1 y.2) (Finset.mem_attach S_fin ⟨y, hy⟩)
      omega
    obtain ⟨K, hJK, hK⟩ := hK_ex
    set S₁ : Finset ℕ := S_fin.filter (fun y ↦ y ∈ (Finset.range J).image n')
    set S₂ : Finset ℕ := S_fin \ S₁
    have hS₁_le : ∑ y ∈ S₁, |a y| ≤ ∑ y ∈ (Finset.range J).image n', |a y| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro y _ _; exact abs_nonneg _
    have hS₂_sub : S₂ ⊆ (Finset.Ico J K).image n' := by
      intro y hy
      simp only [S₂, Finset.mem_sdiff, S₁, Finset.mem_filter] at hy
      obtain ⟨hy_in, hy_not⟩ := hy
      obtain ⟨j, hjK, rfl⟩ := hK y hy_in
      have hjJ : J ≤ j := by
        by_contra hlt
        exact hy_not ⟨hy_in, Finset.mem_image_of_mem n' (Finset.mem_range.mpr (not_le.mp hlt))⟩
      exact Finset.mem_image_of_mem n' (Finset.mem_Ico.mpr ⟨hjJ, hjK⟩)
    have hS₂_le : ∑ y ∈ S₂, |a y| ≤ T - ∑ i ∈ Finset.range J, a (n' i) := by
      calc
        ∑ y ∈ S₂, |a y| ≤ ∑ y ∈ (Finset.Ico J K).image n', |a y| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub
          intro y _ _; exact abs_nonneg _
        _ = ∑ j ∈ Finset.Ico J K, |a (n' j)| := Finset.sum_image (Set.injOn_of_injective hn'_inj)
        _ = ∑ j ∈ Finset.Ico J K, a (n' j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hmem : n' j ∈ A_plus := hmem_plus j (Finset.mem_Ico.mp hj).1
          simp only [A_plus, Set.mem_ofPred_eq] at hmem
          exact abs_of_nonneg hmem
        _ = ∑ i ∈ Finset.range K, a (n' i) - ∑ i ∈ Finset.range J, a (n' i) := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ a (n' i)) hJK
          linarith
        _ = (state K).2.1 - ∑ i ∈ Finset.range J, a (n' i) := by rw [hsum_eq K]
        _ ≤ T - ∑ i ∈ Finset.range J, a (n' i) := by
          have hlt := hJ K hJK
          rw [htarget_const K hJK] at hlt
          linarith
    have hsplit_S : ∑ y ∈ S_fin, |a y| = ∑ y ∈ S₁, |a y| + ∑ y ∈ S₂, |a y| := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, S₁, Finset.mem_filter]
      tauto
    dsimp
    rw [hS_eq, hsplit_S]
    linarith
  have h_if_inf : ({ j | (state j).2.1 < ((state j).2.2 : ℝ) } : Set ℕ).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J, ¬ ((state j).2.1 < ((state j).2.2 : ℝ)) := by
      rcases hfin.bddAbove with ⟨J₀, hJ₀⟩
      refine ⟨J₀ + 1, fun j hj ↦ ?_⟩
      by_contra hlt
      have : j ≤ J₀ := hJ₀ hlt
      omega
    have hstep_else : ∀ d : ℕ, (state (J + d)).2.1 ≤ (state J).2.1 ∧
        (state (J + d)).2.2 = (state J).2.2 + d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, hstate_succ]
        dsimp [step]
        have hnot := hJ (J + d) (by omega)
        simp only [hnot, ↓reduceIte]
        have hmem : a (Nat.min { n ∈ A_minus | n ∉ (state (J + d)).1 }) < 0 :=
          (Nat.min_spec (hminus_ne (state (J + d)).1)).1.1
        constructor <;> [linarith; omega]
    obtain ⟨d, hd⟩ := exists_nat_gt (state J).2.1
    have hnot := hJ (J + d) (by omega)
    obtain ⟨h1', h2'⟩ := hstep_else d
    have hcast : ((state (J + d)).2.2 : ℝ) = ((state J).2.2 : ℝ) + (d : ℝ) := by
      rw [h2']; push_cast; rfl
    linarith [show (0 : ℝ) ≤ ((state J).2.2 : ℝ) by positivity]
  have hn'_surj : Surjective n' := by
    intro m
    by_contra hm_not
    have hm_union : m ∈ A_plus ∨ m ∈ A_minus := by
      have : m ∈ A_plus ∪ A_minus := by rw [hunion]; trivial
      exact this
    rcases hm_union with hm | hm
    · have hle : ∀ j ∈ { j | (state j).2.1 < ((state j).2.2 : ℝ) }, n' j ≤ m := by
        intro j hj
        dsimp at hj
        dsimp [n', step]
        simp only [hj, ↓reduceIte]
        apply (Nat.min_spec (hplus_ne (state j).1)).2
        refine ⟨hm, fun hmem ↦ ?_⟩
        rw [hused j] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        exact hm_not ⟨i, hi⟩
      obtain ⟨B, hB_sub, hB_card⟩ := h_if_inf.exists_subset_card_eq (m + 2)
      have hB_im : B.image n' ⊆ Iic m := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨j, hjB, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j (hB_sub hjB))
      have hcard_eq : (B.image n').card = m + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, hB_card]
      have := Finset.card_le_card hB_im
      rw [hcard_eq, Nat.card_Iic] at this
      omega
    · have hle : ∀ j ∈ { j | ¬ ((state j).2.1 < ((state j).2.2 : ℝ)) }, n' j ≤ m := by
        intro j hj
        dsimp at hj
        dsimp [n', step]
        simp only [hj, ↓reduceIte]
        apply (Nat.min_spec (hminus_ne (state j).1)).2
        refine ⟨hm, fun hmem ↦ ?_⟩
        rw [hused j] at hmem
        simp only [Finset.mem_image, Finset.mem_range] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        exact hm_not ⟨i, hi⟩
      obtain ⟨B, hB_sub, hB_card⟩ := h_else_inf.exists_subset_card_eq (m + 2)
      have hB_im : B.image n' ⊆ Iic m := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨j, hjB, rfl⟩ := hy
        exact Finset.mem_Iic.mpr (hle j (hB_sub hjB))
      have hcard_eq : (B.image n').card = m + 2 := by
        rw [Finset.card_image_of_injective _ hn'_inj, hB_card]
      have := Finset.card_le_card hB_im
      rw [hcard_eq, Nat.card_Iic] at this
      omega
  have htarget_unbounded : ∀ k : ℕ, ∃ j, k ≤ (state j).2.2 := by
    intro k
    induction k with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨j₀, hj₀⟩ := ih
      obtain ⟨j, hj_else, hj_gt⟩ := h_else_inf.exists_gt j₀
      refine ⟨j + 1, ?_⟩
      rw [hstate_succ]
      dsimp [step]
      dsimp at hj_else
      simp only [hj_else, ↓reduceIte]
      have hle := htarget_mono (le_of_lt hj_gt)
      dsimp at hle
      omega
  have hconv_zero : atTop.Tendsto (a ∘ n') (nhds 0) := by
    have ha_zero : atTop.Tendsto a (nhds 0) := by
      have hdecay := Series.decay_of_converges ha
      rw [Filter.Tendsto.int_natCast_atTop] at hdecay
      convert hdecay using 1
      ext n
      simp
    have hn'_atTop : atTop.Tendsto n' atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      set S : Finset ℕ := (Finset.range M).preimage n' (Set.injOn_of_injective hn'_inj)
      refine ⟨S.sup id + 1, fun j hj ↦ ?_⟩
      by_contra hlt
      simp only [not_le] at hlt
      have hjS : j ∈ S := Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)
      have hle : j ≤ S.sup id := Finset.le_sup (f := id) hjS
      omega
    exact ha_zero.comp hn'_atTop
  refine ⟨n', ⟨hn'_inj, hn'_surj⟩, ?_⟩
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  rw [Metric.tendsto_atTop] at hconv_zero
  obtain ⟨J₀, hJ₀⟩ := hconv_zero 1 one_pos
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M + 2)
  obtain ⟨j_k, hj_k⟩ := htarget_unbounded k₀
  obtain ⟨j₁, hj₁_else, hj₁_gt⟩ := h_else_inf.exists_gt (max J₀ j_k)
  have hj₁_ge_J₀ : J₀ ≤ j₁ := le_trans (le_max_left _ _) (le_of_lt hj₁_gt)
  have hj₁_ge_jk : j_k ≤ j₁ := le_trans (le_max_right _ _) (le_of_lt hj₁_gt)
  have hj₁_target : k₀ ≤ (state j₁).2.2 := le_trans hj_k (htarget_mono hj₁_ge_jk)
  have hj₁_sum : ((state j₁).2.2 : ℝ) ≤ (state j₁).2.1 := not_lt.mp hj₁_else
  have hind : ∀ d : ℕ, ((state (j₁ + d)).2.2 : ℝ) - 2 < (state (j₁ + d)).2.1 := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero]
      linarith
    | succ d ih =>
      rw [← add_assoc, hstate_succ]
      dsimp [step]
      by_cases hlt : (state (j₁ + d)).2.1 < ((state (j₁ + d)).2.2 : ℝ)
      · simp only [hlt, ↓reduceIte]
        have hmem : a (Nat.min { n ∈ A_plus | n ∉ (state (j₁ + d)).1 }) ≥ 0 :=
          (Nat.min_spec (hplus_ne (state (j₁ + d)).1)).1.1
        linarith
      · simp only [hlt, ↓reduceIte]
        have hge : ((state (j₁ + d)).2.2 : ℝ) ≤ (state (j₁ + d)).2.1 := not_lt.mp hlt
        have ha_small : |a (n' (j₁ + d))| < 1 := by
          simpa [Real.dist_eq] using hJ₀ (j₁ + d) (by omega)
        have ha_gt : -1 < a (n' (j₁ + d)) := (abs_lt.mp ha_small).1
        dsimp [n', step] at ha_gt
        simp only [hlt, ↓reduceIte] at ha_gt
        push_cast
        linarith
  rw [Filter.eventually_atTop]
  refine ⟨(j₁ : ℤ), fun N hN ↦ ?_⟩
  have hN0 : N ≥ 0 := by omega
  have hpart : (a ∘ n' : Series).partial N = (state (N.toNat + 1)).2.1 := by
    rw [hsum_eq (N.toNat + 1)]
    simp only [Series.partial, sum_eq_sum _ hN0, Nat.range_succ_eq_Iic]
    rfl
  rw [EReal.coe_lt_coe_iff, hpart]
  have hd : N.toNat + 1 = j₁ + (N.toNat + 1 - j₁) := by omega
  rw [hd]
  have h1' := hind (N.toNat + 1 - j₁)
  have h2' : (k₀ : ℝ) ≤ ((state (j₁ + (N.toNat + 1 - j₁))).2.2 : ℝ) := by
    exact_mod_cast le_trans hj₁_target (htarget_mono (by omega : j₁ ≤ j₁ + (N.toNat + 1 - j₁)))
  linarith

theorem permute_diverges_of_divergent' {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges)  :
  ∃ f : ℕ → ℕ,  Bijective f ∧ atTop.Tendsto (fun N ↦ ((a ∘ f:Series).partial N : EReal)) (nhds ⊥) := by
  -- [Exercise solution]
  set b : ℕ → ℝ := -a
  have hb : (b : Series).converges := by
    have hsmul := (Series.smul (c := -1) ha).1
    rw [Series.smul_coe a (-1)] at hsmul
    convert hsmul using 1
    ext n
    · rfl
    · by_cases hn : n ≥ 0 <;> simp [hn, b]
  have hb' : ¬ (b : Series).absConverges := by
    intro hconv
    apply ha'
    unfold absConverges at hconv ⊢
    convert hconv using 1
    ext n
    · rfl
    · by_cases hn : n ≥ 0 <;> simp [hn, b]
  obtain ⟨f, hf_bij, hf_top⟩ := permute_diverges_of_divergent hb hb'
  refine ⟨f, hf_bij, ?_⟩
  have hneg_top : atTop.Tendsto (fun N ↦ -((b ∘ f : Series).partial N : EReal)) (nhds ⊥) := by
    simpa using hf_top.neg
  convert hneg_top using 2 with N
  have hpart : (a ∘ f : Series).partial N = -(b ∘ f : Series).partial N := by
    simp only [Series.partial, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ≥ 0 <;> simp [hn, b]
  rw [hpart, EReal.coe_neg]

end Chapter8
