import Mathlib.Tactic
import Analysis.Section_5_epilogue
import Analysis.Section_6_6

/-!
# Analysis I, Section 6.7: Real exponentiation, part II

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Real exponentiation.

Because the Chapter 5 reals have been deprecated in favor of the Mathlib reals, and Mathlib real
exponentiation is defined without first going through rational exponentiation, we will adopt a
somewhat awkward compromise, in that we will initially accept the Mathlib exponentiation operation
(with all its API) when the exponent is a rational, and use this to define a notion of real
exponentiation which in the epilogue to this chapter we will show is identical to the Mathlib operation.
-/

namespace Chapter6

open Sequence Real

/-- Lemma 6.7.1 (Continuity of exponentiation) -/
lemma ratPow_continuous {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 ((fun n ↦ x^(q n:ℝ)):Sequence).Convergent := by
  -- This proof is rearranged slightly from the original text.
  obtain ⟨M, hM, hbound⟩ := bounded_of_convergent ⟨ α, hq ⟩
  obtain h | rfl | h := lt_trichotomy x 1
  . -- [Exercise solution]
    have hx_inv : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr h
    have hx_inv_pos : 0 < x⁻¹ := by positivity
    have hle1 : x ≤ 1 := h.le
    rw [←Cauchy_iff_convergent]
    intro ε hε
    obtain ⟨K, hK, hclose⟩ := lim_of_roots hx_inv_pos (ε * x ^ M) (by positivity)
    obtain ⟨N, hN, hq⟩ := IsCauchy.convergent ⟨ α, hq ⟩ (1 / (K + 1 : ℝ)) (by positivity)
    simp [CloseSeq, dist_eq] at hclose hK hN
    lift N to ℕ using hN
    lift K to ℕ using hK
    specialize hclose K (by simp) (by simp); simp at hclose
    use N, by simp
    intro n hn m hm; simp at hn hm
    specialize hq n (by simp [hn]) m (by simp [hm])
    simp [Close, hn, hm, dist_eq] at hq ⊢
    have : 0 ≤ (N : ℤ) := by simp
    lift n to ℕ using by linarith
    lift m to ℕ using by linarith
    simp at hn hm hq ⊢
    have h_step : ∀ {a b : ℚ}, a ≤ b → (b : ℝ) ≥ -M → (b : ℝ) - (a : ℝ) ≤ (K + 1 : ℝ)⁻¹ →
        x ^ (a : ℝ) - x ^ (b : ℝ) ≤ ε := by
      intro a b hab hbM hdiff
      have hxb_le : x ^ (b : ℝ) ≤ x ^ (-M) := Real.rpow_le_rpow_of_exponent_ge hx hle1 hbM
      have hpow_diff : (x⁻¹) ^ ((b : ℝ) - (a : ℝ)) ≤ (x⁻¹) ^ (K + 1 : ℝ)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le hx_inv.le hdiff
      have hinv_close : (x⁻¹) ^ (K + 1 : ℝ)⁻¹ - 1 ≤ ε * x ^ M := by
        linarith [abs_le'.mp hclose]
      calc
        x ^ (a : ℝ) - x ^ (b : ℝ)
          = x ^ (b : ℝ) * ((x⁻¹) ^ ((b : ℝ) - (a : ℝ)) - 1) := by
            rw [mul_sub, mul_one, Real.inv_rpow hx.le, ←Real.rpow_neg hx.le, neg_sub,
              ←Real.rpow_add hx, add_sub_cancel]
        _ ≤ x ^ (-M) * ((x⁻¹) ^ (K + 1 : ℝ)⁻¹ - 1) := by
            gcongr
            · rw [sub_nonneg]
              exact Real.one_le_rpow hx_inv.le (by linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab])
        _ ≤ x ^ (-M) * (ε * x ^ M) := by
            gcongr
        _ = ε := by
            rw [mul_comm, mul_assoc, ←Real.rpow_add hx]; simp
    obtain hqq | hqq := le_or_gt (q m) (q n)
    · have hle : x ^ (q n : ℝ) ≤ x ^ (q m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hle1 (by exact_mod_cast hqq)
      rw [abs_of_nonpos (by linarith), neg_sub]
      apply h_step hqq
      · specialize hbound n; simp_all [abs_le']; linarith
      · linarith [abs_le'.mp hq]
    · have hle : x ^ (q m : ℝ) ≤ x ^ (q n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hle1 (by exact_mod_cast hqq.le)
      rw [abs_of_nonneg (by linarith)]
      apply h_step hqq.le
      · specialize hbound m; simp_all [abs_le']; linarith
      · linarith [abs_le'.mp hq]
  . simp; exact ⟨ 1, lim_of_const 1 ⟩
  have h': 1 ≤ x := by linarith
  rw [←Cauchy_iff_convergent]
  intro ε hε
  obtain ⟨K, hK, hclose⟩ := lim_of_roots hx (ε*x^(-M)) (by positivity)
  obtain ⟨N, hN, hq⟩ := IsCauchy.convergent ⟨ α, hq ⟩ (1/(K+1:ℝ)) (by positivity)
  simp [CloseSeq, dist_eq] at hclose hK hN
  lift N to ℕ using hN
  lift K to ℕ using hK
  specialize hclose K (by simp) (by simp); simp at hclose
  use N, by simp
  intro n hn m hm; simp at hn hm
  specialize hq n (by simp [hn]) m (by simp [hm])
  simp [Close, hn, hm, dist_eq] at hq ⊢
  have : 0 ≤ (N:ℤ) := by simp
  lift n to ℕ using by linarith
  lift m to ℕ using by linarith
  simp at hn hm hq ⊢
  obtain hqq | hqq := le_or_gt (q m) (q n)
  . replace : x^(q m:ℝ) ≤ x^(q n:ℝ) := by rw [rpow_le_rpow_left_iff h]; norm_cast
    rw [abs_of_nonneg (by linarith)]
    calc
      _ = x^(q m:ℝ) * (x^(q n - q m:ℝ) - 1) := by ring_nf; rw [←rpow_add (by linarith)]; ring_nf
      _ ≤ x^M * (x^(1/(K+1:ℝ)) - 1) := by
        gcongr <;> try exact h'
        . rw [sub_nonneg]; apply one_le_rpow h'; norm_cast; linarith
        . specialize hbound m; simp_all [abs_le']
        grind [abs_le']
      _ ≤ x^M * (ε * x^(-M)) := by gcongr; grind [abs_le']
      _ = ε := by rw [mul_comm, mul_assoc, ←rpow_add]; simp; linarith
  replace : x^(q n:ℝ) ≤ x^(q m:ℝ) := by rw [rpow_le_rpow_left_iff h]; norm_cast; linarith
  rw [abs_of_nonpos (by linarith)]
  calc
    _ = x^(q n:ℝ) * (x^(q m - q n:ℝ) - 1) := by ring_nf; rw [←rpow_add]; ring_nf; positivity
    _ ≤ x^M * (x^(1/(K+1:ℝ)) - 1) := by
      gcongr <;> try exact h'
      . rw [sub_nonneg]; apply one_le_rpow h'; norm_cast; linarith
      . specialize hbound n; simp_all [abs_le']
      grind [abs_le']
    _ ≤ x^M * (ε * x^(-M)) := by gcongr; simp_all [abs_le']
    _ = ε := by rw [mul_comm, mul_assoc, ←rpow_add]; simp; positivity


lemma ratPow_lim_uniq {x α:ℝ} (hx: x > 0) {q q': ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α)
 (hq': ((fun n ↦ (q' n:ℝ)):Sequence).TendsTo α) :
 lim ((fun n ↦ x^(q n:ℝ)):Sequence) = lim ((fun n ↦ x^(q' n:ℝ)):Sequence) := by
 -- This proof is written to follow the structure of the original text.
  set r := q - q'
  suffices : (fun n ↦ x^(r n:ℝ):Sequence).TendsTo 1
  . rw [←mul_one (lim ((fun n ↦ x^(q' n:ℝ)):Sequence))]
    rw [lim_eq] at this
    convert (lim_mul (b := (fun n ↦ x^(r n:ℝ):Sequence)) (ratPow_continuous hx hq') this.1).2
    . rw [mul_coe]
      rcongr _ n
      rw [←rpow_add (by linarith)]
      simp [r]
    exact this.2.symm
  intro ε hε
  have h1 := lim_of_roots hx
  have h2 := tendsTo_inv h1 (by norm_num)
  obtain ⟨K1, hK1, h3⟩ := h1 ε hε
  obtain ⟨K2, hK2, h4⟩ := h2 ε hε
  simp [Inv.inv] at hK1 hK2
  lift K1 to ℕ using hK1; lift K2 to ℕ using hK2
  simp [inv_coe] at h4
  set K := max K1 K2
  have hr := tendsTo_sub hq hq'
  rw [sub_coe] at hr
  obtain ⟨N, hN, hr⟩ := hr (1 / (K + 1:ℝ)) (by positivity)
  refine ⟨ N, by simp_all, ?_ ⟩
  intro n hn; simp at hn
  specialize h3 K (by simp [K]); specialize h4 K (by simp [K])
  simp [hn, dist_eq, abs_le', K, -Nat.cast_max] at h3 h4 ⊢
  specialize hr n (by simp [hn])
  simp [Close, hn, abs_le'] at hr
  obtain h | rfl | h := lt_trichotomy x 1
  . -- [Exercise solution]
    have h5 : x ^ (K + 1 : ℝ)⁻¹ ≤ x ^ (r n.toNat : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx h.le (by simp_all [r])
    have h6 : x ^ (r n.toNat : ℝ) ≤ (x ^ (K + 1 : ℝ)⁻¹)⁻¹ := by
      rw [←rpow_neg hx.le]
      exact Real.rpow_le_rpow_of_exponent_ge hx h.le (by simp [r]; linarith)
    constructor <;> linarith
  . simp; linarith
  have h5 : x ^ (r n.toNat:ℝ) ≤ x^(K + 1:ℝ)⁻¹ := by gcongr; linarith; simp_all [r]
  have h6 : (x^(K + 1:ℝ)⁻¹)⁻¹ ≤ x ^ (r n.toNat:ℝ) := by
    rw [←rpow_neg (by linarith)]
    gcongr; linarith
    simp [r]; linarith
  constructor <;> linarith

theorem Real.eq_lim_of_rat (α:ℝ) : ∃ q: ℕ → ℚ, ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α := by
  obtain ⟨q, hcauchy, hLIM⟩ := (Chapter5.Real.equivR.symm α).eq_lim; use q
  apply lim_eq_LIM at hcauchy
  simp only [←hLIM, Equiv.apply_symm_apply] at hcauchy
  convert hcauchy; aesop

/-- Definition 6.7.2 (Exponentiation to a real exponent) -/
noncomputable abbrev Real.rpow (x:ℝ) (α:ℝ) :ℝ := lim ((fun n ↦ x^((eq_lim_of_rat α).choose n:ℝ)):Sequence)

lemma Real.rpow_eq_lim_ratPow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 rpow x α = lim ((fun n ↦ x^(q n:ℝ)):Sequence) :=
   ratPow_lim_uniq hx (eq_lim_of_rat α).choose_spec hq

lemma Real.ratPow_tendsto_rpow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 ((fun n ↦ x^(q n:ℝ)):Sequence).TendsTo (rpow x α) := by
  rw [lim_eq]
  exact ⟨ ratPow_continuous hx hq, (rpow_eq_lim_ratPow hx hq).symm ⟩

lemma Real.rpow_of_rat_eq_ratPow {x:ℝ} (hx: x > 0) {q: ℚ} :
  rpow x (q:ℝ) = x^(q:ℝ) := by
  convert rpow_eq_lim_ratPow hx (α := q) (lim_of_const _)
  exact (lim_eq.mp (lim_of_const _)).2.symm

/-- Proposition 6.7.3(a) / Exercise 6.7.1 -/
theorem Real.ratPow_nonneg {x:ℝ} (hx: x > 0) (q:ℝ) : rpow x q ≥ 0 := by
  -- [Exercise solution]
  obtain ⟨q', hq'⟩ := eq_lim_of_rat q
  have hlim := (Sequence.tendsTo_iff _ _).mp (ratPow_tendsto_rpow hx hq')
  by_contra! hlt
  obtain ⟨N, hN⟩ := hlim (-rpow x q / 2) (by linarith)
  set n : ℕ := N.toNat
  have hn : (n : ℤ) ≥ N := by omega
  have hclose := hN n hn
  simp at hclose
  have hpos : x ^ (q' n : ℝ) > 0 := Real.rpow_pos_of_pos hx _
  linarith [(abs_le.mp hclose).2]

/-- Proposition 6.7.3(b) -/
theorem Real.ratPow_add {x:ℝ} (hx: x > 0) (q r:ℝ) : rpow x (q+r) = rpow x q * rpow x r := by
  obtain ⟨q', hq'⟩ := eq_lim_of_rat q
  obtain ⟨r', hr'⟩ := eq_lim_of_rat r
  have hq'r' := tendsTo_add hq' hr'
  rw [add_coe] at hq'r'
  convert_to ((fun n ↦ ((q' n + r' n:ℚ):ℝ)):Sequence).TendsTo (q + r) at hq'r'
  . aesop
  have h1 := ratPow_continuous hx hq'
  have h2 := ratPow_continuous hx hr'
  rw [rpow_eq_lim_ratPow hx hq', rpow_eq_lim_ratPow hx hr', rpow_eq_lim_ratPow hx hq'r', ←(lim_mul h1 h2).2, mul_coe]
  rcongr n; rw [←rpow_add]; simp; linarith


/-- Proposition 6.7.3(b) / Exercise 6.7.1 -/
theorem Real.ratPow_ratPow {x:ℝ} (hx: x > 0) (q r:ℝ) : rpow (rpow x q) r = rpow x (q*r) := by
  -- [Exercise solution]
  have hy : rpow x q > 0 := by
    have hnn := ratPow_nonneg hx q
    have hne : rpow x q ≠ 0 := by
      intro h0
      have h1 : rpow x q * rpow x (-q) = 1 := by
        rw [←ratPow_add hx, add_neg_cancel]
        simpa using rpow_of_rat_eq_ratPow hx (q := 0)
      rw [h0, zero_mul] at h1
      norm_num at h1
    exact lt_of_le_of_ne hnn hne.symm
  have hrpow_one : ∀ (z : ℝ), z > 0 → rpow z 1 = z := by
    intro z hz
    simpa using rpow_of_rat_eq_ratPow hz (q := 1)
  have hrpow_neg : ∀ (z : ℝ), z > 0 → ∀ u : ℝ, rpow z (-u) = (rpow z u)⁻¹ := by
    intro z hz u
    have h1 : rpow z u * rpow z (-u) = 1 := by
      rw [←ratPow_add hz, add_neg_cancel]
      simpa using rpow_of_rat_eq_ratPow hz (q := 0)
    exact eq_inv_of_mul_eq_one_right h1
  have h_nat : ∀ (z : ℝ), z > 0 → ∀ (u : ℝ) (k : ℕ), (rpow z u) ^ k = rpow z ((k : ℝ) * u) := by
    intro z hz u k
    induction k with
    | zero =>
      simp
      simpa using (rpow_of_rat_eq_ratPow hz (q := 0)).symm
    | succ k ih =>
      rw [_root_.pow_succ, ih, ←ratPow_add hz]
      have harg : (k : ℝ) * u + u = ((k + 1 : ℕ) : ℝ) * u := by push_cast; ring
      rw [harg]
  have h_int : ∀ a : ℤ, rpow (rpow x q) (a : ℝ) = rpow x (q * (a : ℝ)) := by
    intro a
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · simp only [Int.cast_natCast]
      have h1 := h_nat (rpow x q) hy 1 m
      rw [hrpow_one (rpow x q) hy, mul_one] at h1
      have h2 := h_nat x hx q m
      rw [mul_comm (m : ℝ) q] at h2
      exact h1.symm.trans h2
    · simp only [Int.cast_neg, Int.cast_natCast]
      rw [hrpow_neg (rpow x q) hy (m : ℝ), mul_neg, hrpow_neg x hx (q * (m : ℝ))]
      have h1 := h_nat (rpow x q) hy 1 m
      rw [hrpow_one (rpow x q) hy, mul_one] at h1
      have h2 := h_nat x hx q m
      rw [mul_comm (m : ℝ) q] at h2
      rw [←h1, h2]
  have h_rat : ∀ r' : ℚ, rpow (rpow x q) (r' : ℝ) = rpow x (q * (r' : ℝ)) := by
    intro r'
    set b : ℕ := r'.den
    have hb : b ≠ 0 := r'.den_nz
    set u := rpow (rpow x q) (r' : ℝ)
    set v := rpow x (q * (r' : ℝ))
    have hu : 0 ≤ u := ratPow_nonneg hy _
    have hv : 0 ≤ v := ratPow_nonneg hx _
    have hbr : (b : ℝ) * (r' : ℝ) = (r'.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast Rat.mul_den_eq_num r'
    have huv : u ^ b = v ^ b := by
      dsimp [u, v]
      rw [h_nat (rpow x q) hy (r' : ℝ) b, h_nat x hx (q * (r' : ℝ)) b, hbr]
      have hqbr : (b : ℝ) * (q * (r' : ℝ)) = q * (r'.num : ℝ) := by
        calc (b : ℝ) * (q * (r' : ℝ)) = q * ((b : ℝ) * (r' : ℝ)) := by ring
          _ = q * (r'.num : ℝ) := by rw [hbr]
      rw [hqbr, h_int r'.num]
    exact (pow_left_inj₀ hu hv hb).mp huv
  have hrpow_mono_le : ∀ {u v : ℝ}, u ≤ v →
      (x ≥ 1 → rpow x u ≤ rpow x v) ∧ (x ≤ 1 → rpow x v ≤ rpow x u) := by
    intro u v huv
    obtain rfl | huv_lt := eq_or_lt_of_le huv
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    obtain ⟨u_seq, hu_seq⟩ := eq_lim_of_rat u
    obtain ⟨v_seq, hv_seq⟩ := eq_lim_of_rat v
    have hu_lim := (Sequence.tendsTo_iff _ _).mp (ratPow_tendsto_rpow hx hu_seq)
    have hv_lim := (Sequence.tendsTo_iff _ _).mp (ratPow_tendsto_rpow hx hv_seq)
    have hu_q := (Sequence.tendsTo_iff _ _).mp hu_seq
    have hv_q := (Sequence.tendsTo_iff _ _).mp hv_seq
    have hev : ∃ N : ℤ, ∀ n : ℕ, (n : ℤ) ≥ N → u_seq n ≤ v_seq n := by
      obtain ⟨N1, hN1⟩ := hu_q ((v - u) / 3) (by linarith)
      obtain ⟨N2, hN2⟩ := hv_q ((v - u) / 3) (by linarith)
      refine ⟨max N1 N2, fun n hn ↦ ?_⟩
      have h1 := hN1 n (le_trans (le_max_left _ _) hn)
      have h2 := hN2 n (le_trans (le_max_right _ _) hn)
      simp at h1 h2
      have : (u_seq n : ℝ) ≤ (v_seq n : ℝ) := by
        linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
      exact_mod_cast this
    obtain ⟨N0, hN0⟩ := hev
    constructor
    · intro hx1
      by_contra! hgt
      have hδ : (rpow x u - rpow x v) / 3 > 0 := by linarith
      obtain ⟨N1, hN1⟩ := hu_lim ((rpow x u - rpow x v) / 3) hδ
      obtain ⟨N2, hN2⟩ := hv_lim ((rpow x u - rpow x v) / 3) hδ
      set n : ℕ := (max N0 (max N1 N2)).toNat
      have hn0 : (n : ℤ) ≥ N0 := by omega
      have hn1 : (n : ℤ) ≥ N1 := by omega
      have hn2 : (n : ℤ) ≥ N2 := by omega
      have h1 := hN1 n hn1
      have h2 := hN2 n hn2
      simp at h1 h2
      have hpow_le : x ^ (u_seq n : ℝ) ≤ x ^ (v_seq n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hN0 n hn0)
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · intro hx1
      by_contra! hgt
      have hδ : (rpow x v - rpow x u) / 3 > 0 := by linarith
      obtain ⟨N1, hN1⟩ := hu_lim ((rpow x v - rpow x u) / 3) hδ
      obtain ⟨N2, hN2⟩ := hv_lim ((rpow x v - rpow x u) / 3) hδ
      set n : ℕ := (max N0 (max N1 N2)).toNat
      have hn0 : (n : ℤ) ≥ N0 := by omega
      have hn1 : (n : ℤ) ≥ N1 := by omega
      have hn2 : (n : ℤ) ≥ N2 := by omega
      have h1 := hN1 n hn1
      have h2 := hN2 n hn2
      simp at h1 h2
      have hpow_le : x ^ (v_seq n : ℝ) ≤ x ^ (u_seq n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by exact_mod_cast hN0 n hn0)
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hrpow_cont_zero : ∀ {w : ℕ → ℝ}, ((fun n ↦ w n) : Sequence).TendsTo 0 →
      ((fun n ↦ rpow x (w n)) : Sequence).TendsTo 1 := by
    intro w hw
    rw [Sequence.tendsTo_iff]
    intro ε hε
    have h1 := lim_of_roots hx
    have h2 := tendsTo_inv h1 (by norm_num)
    have h1' := (Sequence.tendsTo_iff _ _).mp h1
    have h2' := (Sequence.tendsTo_iff _ _).mp h2
    obtain ⟨K1, hK1⟩ := h1' ε hε
    obtain ⟨K2, hK2⟩ := h2' ε hε
    set K : ℕ := (max K1 (max K2 0)).toNat
    have hk1 := hK1 K (by omega)
    have hk2 := hK2 K (by omega)
    simp [inv_coe] at hk1 hk2
    have hw' := (Sequence.tendsTo_iff _ _).mp hw
    obtain ⟨N, hN⟩ := hw' ((K + 1 : ℝ)⁻¹) (by positivity)
    refine ⟨max N 0, fun n hn ↦ ?_⟩
    have hn0 : 0 ≤ n := le_trans (le_max_right _ _) hn
    lift n to ℕ using hn0
    have hwn := hN n (le_trans (le_max_left _ _) hn)
    simp at hwn ⊢
    set q_pos : ℚ := 1 / ((K : ℚ) + 1)
    set q_neg : ℚ := -1 / ((K : ℚ) + 1)
    have hq_pos_eq : (q_pos : ℝ) = (K + 1 : ℝ)⁻¹ := by push_cast [q_pos]; rw [one_div]
    have hq_neg_eq : (q_neg : ℝ) = -(K + 1 : ℝ)⁻¹ := by push_cast [q_neg]; rw [neg_div, one_div]
    have hrpow_pos : rpow x (q_pos : ℝ) = x ^ (1 / (K + 1 : ℝ)) := by
      rw [rpow_of_rat_eq_ratPow hx, hq_pos_eq, one_div]
    have hrpow_neg_val : rpow x (q_neg : ℝ) = (x ^ (1 / (K + 1 : ℝ)))⁻¹ := by
      rw [rpow_of_rat_eq_ratPow hx, hq_neg_eq, Real.rpow_neg hx.le, one_div]
    have hwn_le : w n ≤ (q_pos : ℝ) := by linarith [(abs_le.mp hwn).2, hq_pos_eq]
    have hwn_ge : (q_neg : ℝ) ≤ w n := by linarith [(abs_le.mp hwn).1, hq_neg_eq]
    obtain hx1 | hx1 := le_total x 1
    · have hle_right := (hrpow_mono_le hwn_ge).2 hx1
      have hle_left := (hrpow_mono_le hwn_le).2 hx1
      rw [hrpow_pos] at hle_left
      rw [hrpow_neg_val] at hle_right
      rw [one_div] at hle_left hle_right
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hk1).1], by linarith [(abs_le.mp hk2).2]⟩
    · have hle_left := (hrpow_mono_le hwn_ge).1 hx1
      have hle_right := (hrpow_mono_le hwn_le).1 hx1
      rw [hrpow_pos] at hle_right
      rw [hrpow_neg_val] at hle_left
      rw [one_div] at hle_left hle_right
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hk2).1], by linarith [(abs_le.mp hk1).2]⟩
  obtain ⟨r_seq, hr_seq⟩ := eq_lim_of_rat r
  have hLHS : ((fun n ↦ rpow x (q * (r_seq n : ℝ))) : Sequence).TendsTo (rpow (rpow x q) r) := by
    have h := ratPow_tendsto_rpow hy hr_seq
    have heq : ((fun n ↦ rpow x (q * (r_seq n : ℝ))) : Sequence) =
        ((fun n ↦ (rpow x q) ^ (r_seq n : ℝ)) : Sequence) := by
      congr 1; ext n; rw [←rpow_of_rat_eq_ratPow hy, h_rat]
    rw [heq]
    exact h
  have hw : ((fun n ↦ q * ((r_seq n : ℝ) - r)) : Sequence).TendsTo 0 := by
    have hsub := Sequence.tendsTo_sub hr_seq (Sequence.lim_of_const r)
    have hsmul := Sequence.tendsTo_smul q hsub
    simpa [Sequence.sub_coe, Sequence.smul_coe] using hsmul
  have hRHS : ((fun n ↦ rpow x (q * (r_seq n : ℝ))) : Sequence).TendsTo (rpow x (q * r)) := by
    have hmul := Sequence.tendsTo_mul (Sequence.lim_of_const (rpow x (q * r))) (hrpow_cont_zero hw)
    rw [mul_one, Sequence.mul_coe] at hmul
    have heq : ((fun n ↦ rpow x (q * (r_seq n : ℝ))) : Sequence) =
        ((fun n ↦ rpow x (q * r) * rpow x (q * ((r_seq n : ℝ) - r))) : Sequence) := by
      congr 1; ext n; rw [←ratPow_add hx]; congr 1; ring
    rw [heq]
    exact hmul
  by_contra! hne
  exact Sequence.tendsTo_unique _ hne ⟨hLHS, hRHS⟩

/-- Proposition 6.7.3(c) / Exercise 6.7.1 -/
theorem Real.ratPow_neg {x:ℝ} (hx: x > 0) (q:ℝ) : rpow x (-q) = 1 / rpow x q := by
  -- [Exercise solution]
  have h1 : rpow x q * rpow x (-q) = 1 := by
    rw [←ratPow_add hx, add_neg_cancel]
    simpa using rpow_of_rat_eq_ratPow hx (q := 0)
  have hne : rpow x q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  rw [eq_div_iff hne, mul_comm]
  exact h1

/-- Proposition 6.7.3(d) / Exercise 6.7.1 -/
theorem Real.ratPow_mono {x y:ℝ} (hx: x > 0) (hy: y > 0) {q:ℝ} (h: q > 0) : x > y ↔ rpow x q > rpow y q := by
  -- [Exercise solution]
  have hgt_one : ∀ {z : ℝ}, z > 1 → ∀ {u : ℝ}, u > 0 → rpow z u > 1 := by
    intro z hz u hu
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu
    set s : ℚ := 1 / ((m : ℚ) + 1)
    have hs_pos : (0 : ℝ) < s := by positivity
    have hs_lt : (s : ℝ) < u := by simpa [s] using hm
    obtain ⟨u_seq, hu_seq⟩ := eq_lim_of_rat u
    have hu_lim := (Sequence.tendsTo_iff _ _).mp (ratPow_tendsto_rpow (by linarith : z > 0) hu_seq)
    have hu_q := (Sequence.tendsTo_iff _ _).mp hu_seq
    have hzs : z ^ (s : ℝ) > 1 := Real.one_lt_rpow hz hs_pos
    by_contra! hle
    have hδ : (z ^ (s : ℝ) - 1) / 2 > 0 := by linarith
    obtain ⟨N1, hN1⟩ := hu_lim ((z ^ (s : ℝ) - 1) / 2) hδ
    obtain ⟨N2, hN2⟩ := hu_q (u - s) (by linarith)
    set n : ℕ := (max N1 N2).toNat
    have h1 := hN1 n (by omega)
    have h2 := hN2 n (by omega)
    simp at h1 h2
    have hsn : (s : ℝ) ≤ (u_seq n : ℝ) := by linarith [(abs_le.mp h2).1]
    have hpow : z ^ (s : ℝ) ≤ z ^ (u_seq n : ℝ) := Real.rpow_le_rpow_of_exponent_le hz.le hsn
    linarith [(abs_le.mp h1).2]
  have hmul : ∀ {a b : ℝ}, a > 0 → b > 0 → rpow (a * b) q = rpow a q * rpow b q := by
    intro a b ha hb
    obtain ⟨q', hq'⟩ := eq_lim_of_rat q
    have h1 := ratPow_continuous ha hq'
    have h2 := ratPow_continuous hb hq'
    rw [rpow_eq_lim_ratPow (mul_pos ha hb) hq', rpow_eq_lim_ratPow ha hq',
      rpow_eq_lim_ratPow hb hq', ←(lim_mul h1 h2).2, mul_coe]
    rcongr n
    rw [mul_rpow ha.le hb.le]
  have hpos_rpow : ∀ {a : ℝ}, a > 0 → rpow a q > 0 := by
    intro a ha
    have hnn := ratPow_nonneg ha q
    have hne : rpow a q ≠ 0 := by
      intro h0
      have h1 : rpow a q * rpow a (-q) = 1 := by
        rw [←ratPow_add ha, add_neg_cancel]
        simpa using rpow_of_rat_eq_ratPow ha (q := 0)
      rw [h0, zero_mul] at h1
      norm_num at h1
    exact lt_of_le_of_ne hnn hne.symm
  have hfwd : ∀ {a b : ℝ}, a > 0 → b > 0 → a > b → rpow a q > rpow b q := by
    intro a b ha hb hab
    have hz : a / b > 1 := (one_lt_div hb).mpr hab
    have hzx := hgt_one hz h
    have hby := hpos_rpow hb
    have ha_eq : a = (a / b) * b := by field_simp
    conv_lhs => rw [ha_eq]
    rw [hmul (by linarith) hb]
    nlinarith
  constructor
  · exact hfwd hx hy
  · intro hpow
    obtain hlt | rfl | hgt := lt_trichotomy x y
    · exact False.elim (lt_asymm hpow (hfwd hy hx hlt))
    · exact False.elim (lt_irrefl _ hpow)
    · exact hgt

/-- Proposition 6.7.3(e) (base greater than one) / Exercise 6.7.1 -/
theorem Real.ratPow_mono_of_gt_one {x:ℝ} (hx: x > 1) {q r:ℝ} : rpow x q > rpow x r ↔ q > r := by
  -- [Exercise solution]
  have hx0 : x > 0 := by linarith
  have hgt_one : ∀ {u : ℝ}, u > 0 → rpow x u > 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu
    set s : ℚ := 1 / ((m : ℚ) + 1)
    have hs_pos : (0 : ℝ) < s := by positivity
    have hs_lt : (s : ℝ) < u := by simpa [s] using hm
    obtain ⟨u_seq, hu_seq⟩ := eq_lim_of_rat u
    have hu_lim := (Sequence.tendsTo_iff _ _).mp (ratPow_tendsto_rpow hx0 hu_seq)
    have hu_q := (Sequence.tendsTo_iff _ _).mp hu_seq
    have hxs : x ^ (s : ℝ) > 1 := Real.one_lt_rpow hx hs_pos
    by_contra! hle
    have hδ : (x ^ (s : ℝ) - 1) / 2 > 0 := by linarith
    obtain ⟨N1, hN1⟩ := hu_lim ((x ^ (s : ℝ) - 1) / 2) hδ
    obtain ⟨N2, hN2⟩ := hu_q (u - s) (by linarith)
    set n : ℕ := (max N1 N2).toNat
    have h1 := hN1 n (by omega)
    have h2 := hN2 n (by omega)
    simp at h1 h2
    have hsn : (s : ℝ) ≤ (u_seq n : ℝ) := by linarith [(abs_le.mp h2).1]
    have hpow : x ^ (s : ℝ) ≤ x ^ (u_seq n : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hsn
    linarith [(abs_le.mp h1).2]
  have hpos_rpow : ∀ u : ℝ, rpow x u > 0 := by
    intro u
    have hnn := ratPow_nonneg hx0 u
    have hne : rpow x u ≠ 0 := by
      intro h0
      have h1 : rpow x u * rpow x (-u) = 1 := by
        rw [←ratPow_add hx0, add_neg_cancel]
        simpa using rpow_of_rat_eq_ratPow hx0 (q := 0)
      rw [h0, zero_mul] at h1
      norm_num at h1
    exact lt_of_le_of_ne hnn hne.symm
  have hfwd : ∀ {a b : ℝ}, a > b → rpow x a > rpow x b := by
    intro a b hab
    have hdiff := hgt_one (by linarith : a - b > 0)
    have hb := hpos_rpow b
    have ha : rpow x a = rpow x (a - b) * rpow x b := by
      rw [←ratPow_add hx0, sub_add_cancel]
    rw [ha]
    nlinarith
  constructor
  · intro hpow
    obtain hlt | rfl | hgt := lt_trichotomy q r
    · exact False.elim (lt_asymm hpow (hfwd hlt))
    · exact False.elim (lt_irrefl _ hpow)
    · exact hgt
  · exact hfwd

/-- Proposition 6.7.3(e) (base less than one) / Exercise 6.7.1 -/
theorem Real.ratPow_mono_of_lt_one {x:ℝ} (hx0: 0 < x) (hx: x < 1) {q r:ℝ} : rpow x q > rpow x r ↔ q < r := by
  -- [Exercise solution]
  have hx_inv : x⁻¹ > 1 := (one_lt_inv₀ hx0).mpr hx
  have hx_inv0 : x⁻¹ > 0 := by positivity
  have h_prod : ∀ s : ℝ, rpow x s * rpow x⁻¹ s = 1 := by
    intro s
    obtain ⟨s', hs'⟩ := eq_lim_of_rat s
    have h1 := ratPow_continuous hx0 hs'
    have h2 := ratPow_continuous hx_inv0 hs'
    rw [rpow_eq_lim_ratPow hx0 hs', rpow_eq_lim_ratPow hx_inv0 hs', ←(lim_mul h1 h2).2, mul_coe]
    have hconst : ((fun n ↦ x ^ (s' n : ℝ) * x⁻¹ ^ (s' n : ℝ)) : Sequence) =
        ((fun _ : ℕ ↦ (1 : ℝ)) : Sequence) := by
      congr 1; ext n; rw [←mul_rpow hx0.le hx_inv0.le, mul_inv_cancel₀ hx0.ne', one_rpow]
    rw [hconst]
    exact (lim_eq.mp (lim_of_const 1)).2
  have hinv_pos : ∀ s : ℝ, rpow x⁻¹ s > 0 := by
    intro s
    have hnn := ratPow_nonneg hx_inv0 s
    have hne : rpow x⁻¹ s ≠ 0 := by
      intro h0
      have h1 := h_prod s
      rw [h0, mul_zero] at h1
      norm_num at h1
    exact lt_of_le_of_ne hnn hne.symm
  have h_eq : ∀ s : ℝ, rpow x s = 1 / rpow x⁻¹ s := by
    intro s
    rw [eq_div_iff (hinv_pos s).ne']
    exact h_prod s
  rw [h_eq q, h_eq r, gt_iff_lt, one_div_lt_one_div (hinv_pos r) (hinv_pos q)]
  exact ratPow_mono_of_gt_one hx_inv

/-- Proposition 6.7.3(f) / Exercise 6.7.1 -/
theorem Real.ratPow_mul {x y:ℝ} (hx: x > 0) (hy: y > 0) (q:ℝ) : rpow (x*y) q = rpow x q * rpow y q := by
  -- [Exercise solution]
  obtain ⟨q', hq'⟩ := eq_lim_of_rat q
  have h1 := ratPow_continuous hx hq'
  have h2 := ratPow_continuous hy hq'
  rw [rpow_eq_lim_ratPow (mul_pos hx hy) hq', rpow_eq_lim_ratPow hx hq',
    rpow_eq_lim_ratPow hy hq', ←(lim_mul h1 h2).2, mul_coe]
  rcongr n
  rw [mul_rpow hx.le hy.le]

end Chapter6
