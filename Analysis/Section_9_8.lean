import Mathlib.Tactic
import Analysis.Section_9_6

/-!
# Analysis I, Section 9.8: Monotonic functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Review of Mathlib monotonicity concepts.
-/

namespace Chapter9

/-- Definition 9.8.1 -/
theorem MonotoneOn.iff {X: Set ℝ} (f: ℝ → ℝ) : MonotoneOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y ≥ f x := by
  constructor
  . intros; solve_by_elim [le_of_lt]
  intro _ _ _ _ _ hxy; obtain hxy | rfl := le_iff_lt_or_eq.mp hxy
  . solve_by_elim
  simp

theorem StrictMono.iff {X: Set ℝ} (f: ℝ → ℝ) : StrictMonoOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y > f x := by
  constructor <;> intros <;> solve_by_elim

theorem AntitoneOn.iff {X: Set ℝ} (f: ℝ → ℝ) : AntitoneOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y ≤ f x := by
  constructor
  . intros; solve_by_elim [le_of_lt]
  intro _ _ _ _ _ hxy; obtain hxy | rfl := le_iff_lt_or_eq.mp hxy
  . solve_by_elim
  simp

theorem StrictAntitone.iff {X: Set ℝ} (f: ℝ → ℝ) : StrictAntiOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y < f x := by
  constructor <;> intros <;> solve_by_elim

/-- Examples 9.8.2 -/
example : StrictMonoOn (fun x:ℝ ↦ x^2) (.Ici 0) := by
  -- [Exercise solution]
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  nlinarith

example : StrictAntiOn (fun x:ℝ ↦ x^2) (.Iic 0) := by
  -- [Exercise solution]
  intro x hx y hy hxy
  simp only [Set.mem_Iic] at hx hy
  nlinarith

example : ¬ MonotoneOn (fun x:ℝ ↦ x^2) .univ := by
  -- [Exercise solution]
  intro h
  have h1 : (-1 : ℝ)^2 ≤ (0 : ℝ)^2 := h (Set.mem_univ (-1)) (Set.mem_univ 0) (by norm_num)
  norm_num at h1

example : ¬ AntitoneOn (fun x:ℝ ↦ x^2) .univ := by
  -- [Exercise solution]
  intro h
  have h1 : (1 : ℝ)^2 ≤ (0 : ℝ)^2 := h (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num)
  norm_num at h1

example {X:Set ℝ} {f:ℝ → ℝ} (hf: StrictMonoOn f X) : MonotoneOn f X := by
  -- [Exercise solution]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hf hx hy hlt)

example (X:Set ℝ) : MonotoneOn (fun x:ℝ ↦ (6:ℝ)) X := by
  -- [Exercise solution]
  intro x _ y _ _
  exact le_rfl

example (X:Set ℝ) : AntitoneOn (fun x:ℝ ↦ (6:ℝ)) X := by
  -- [Exercise solution]
  intro x _ y _ _
  exact le_rfl

#check nontrivial_iff

example {X:Set ℝ} (hX: Nontrivial X) : ¬ StrictMonoOn (fun x:ℝ ↦ (6:ℝ)) X := by
  -- [Exercise solution]
  intro hf
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := hX.exists_pair_ne
  have hxy : x ≠ y := by simpa using hne
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have := hf hx hy hlt
    linarith
  · have := hf hy hx hlt
    linarith

example (X:Set ℝ) (hX: Nontrivial X) : ¬ StrictAntiOn (fun x:ℝ ↦ (6:ℝ)) X := by
  -- [Exercise solution]
  intro hf
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := hX.exists_pair_ne
  have hxy : x ≠ y := by simpa using hne
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have := hf hx hy hlt
    linarith
  · have := hf hy hx hlt
    linarith

example : ∃ (X:Set ℝ) (f:ℝ → ℝ), ContinuousOn f X ∧ ¬ MonotoneOn f X ∧ ¬ AntitoneOn f X := by
  -- [Exercise solution]
  refine ⟨.univ, (fun x:ℝ ↦ x^2), by fun_prop, ?_, ?_⟩
  · intro h
    have h1 : (-1 : ℝ)^2 ≤ (0 : ℝ)^2 := h (Set.mem_univ (-1)) (Set.mem_univ 0) (by norm_num)
    norm_num at h1
  · intro h
    have h1 : (1 : ℝ)^2 ≤ (0 : ℝ)^2 := h (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num)
    norm_num at h1

example : ∃ (X:Set ℝ) (f:ℝ → ℝ), MonotoneOn f X ∧ ¬ ContinuousOn f X := by
  -- [Exercise solution]
  refine ⟨.univ, (fun x:ℝ ↦ if x ≤ 0 then (0:ℝ) else 1), ?_, ?_⟩
  · intro x _ y _ hxy
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> simp [hx, hy]
    linarith
  · intro hcont
    have h := hcont (0:ℝ) (Set.mem_univ 0)
    rw [ContinuousWithinAt.iff] at h
    obtain ⟨δ, hδ, hclose⟩ := h (1/2) (by norm_num)
    have hx_mem : δ / 2 ∈ Set.univ ∩ Set.Ioo ((0:ℝ) - δ) (0 + δ) := by
      simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and]
      constructor <;> linarith
    have hlt := hclose (δ / 2) hx_mem
    have hnot : ¬ (δ / 2 ≤ 0) := by linarith
    simp [hnot] at hlt
    linarith

/-- Proposition 9.8.3 / Exercise 9.8.4 -/
theorem MonotoneOn.exist_inverse {a b:ℝ} (h: a < b) (f: ℝ → ℝ) (hcont: ContinuousOn f (.Icc a b)) (hmono: StrictMonoOn f (.Icc a b)) :
  f '' (.Icc a b) = .Icc (f a) (f b) ∧
  ∃ finv: ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
  finv '' (.Icc (f a) (f b)) = .Icc a b ∧
  (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
  ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y
   := by
  -- [Exercise solution]
  have himg : f '' (.Icc a b) = .Icc (f a) (f b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmono.monotoneOn ⟨le_rfl, le_of_lt h⟩ hx hx.1,
             hmono.monotoneOn hx ⟨le_of_lt h, le_rfl⟩ hx.2⟩
    · intro hy
      exact intermediate_value_Icc (le_of_lt h) hcont hy
  refine ⟨himg, ?_⟩
  classical
  let finv : ℝ → ℝ := Function.invFunOn f (.Icc a b)
  have hfinv_mem : ∀ y ∈ Set.Icc (f a) (f b), finv y ∈ Set.Icc a b := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_mem hy
  have hright : ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_eq hy
  have hleft : ∀ x ∈ Set.Icc a b, finv (f x) = x := by
    intro x hx
    have hfx_mem : f x ∈ Set.Icc (f a) (f b) := by
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    exact hmono.injOn (hfinv_mem (f x) hfx_mem) hx (hright (f x) hfx_mem)
  have hfinv_mono : StrictMonoOn finv (.Icc (f a) (f b)) := by
    intro y₁ hy₁ y₂ hy₂ hy
    by_contra! hle
    have hfx := hmono.monotoneOn (hfinv_mem y₂ hy₂) (hfinv_mem y₁ hy₁) hle
    rw [hright y₁ hy₁, hright y₂ hy₂] at hfx
    linarith
  have hfinv_img : finv '' (.Icc (f a) (f b)) = .Icc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hfinv_mem y hy
    · intro hx
      refine ⟨f x, ?_, hleft x hx⟩
      rw [← himg]
      exact ⟨x, hx, rfl⟩
  have hfinv_cont : ContinuousOn finv (.Icc (f a) (f b)) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set x₀ := finv y₀
    have hx₀ : x₀ ∈ Set.Icc a b := hfinv_mem y₀ hy₀
    have hy₀_eq : f x₀ = y₀ := hright y₀ hy₀
    let δ₁ : ℝ := if a < x₀ then y₀ - f (max a (x₀ - ε / 2)) else 1
    let δ₂ : ℝ := if x₀ < b then f (min b (x₀ + ε / 2)) - y₀ else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]
      split_ifs with hlt
      · have hx_lo_lt : max a (x₀ - ε / 2) < x₀ := max_lt hlt (by linarith)
        have hx_lo_mem : max a (x₀ - ε / 2) ∈ Set.Icc a b := ⟨le_max_left _ _, le_of_lt (hx_lo_lt.trans_le hx₀.2)⟩
        have hf_lt := hmono hx_lo_mem hx₀ hx_lo_lt
        linarith
      · norm_num
    have hδ₂ : 0 < δ₂ := by
      dsimp [δ₂]
      split_ifs with hlt
      · have hx_hi_gt : x₀ < min b (x₀ + ε / 2) := lt_min hlt (by linarith)
        have hx_hi_mem : min b (x₀ + ε / 2) ∈ Set.Icc a b := ⟨hx₀.1.trans (le_of_lt hx_hi_gt), min_le_left _ _⟩
        have hf_lt := hmono hx₀ hx_hi_mem hx_hi_gt
        linarith
      · norm_num
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro y hy_Icc hy_dist
    rw [Real.dist_eq] at hy_dist ⊢
    obtain ⟨hy_gt, hy_lt⟩ := abs_lt.mp hy_dist
    have hδ_le₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    have hδ_le₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    have h_lower : x₀ - ε < finv y := by
      by_cases hax : a < x₀
      · have hδ₁_eq : δ₁ = y₀ - f (max a (x₀ - ε / 2)) := by simp [δ₁, hax]
        have hx_lo_lt : max a (x₀ - ε / 2) < x₀ := max_lt hax (by linarith)
        have hx_lo_mem : max a (x₀ - ε / 2) ∈ Set.Icc a b := ⟨le_max_left _ _, le_of_lt (hx_lo_lt.trans_le hx₀.2)⟩
        have hfy : f (max a (x₀ - ε / 2)) < y := by linarith
        have hfx_lo_mem : f (max a (x₀ - ε / 2)) ∈ Set.Icc (f a) (f b) := by
          rw [← himg]; exact ⟨_, hx_lo_mem, rfl⟩
        have hfinv_lt := hfinv_mono hfx_lo_mem hy_Icc hfy
        rw [hleft _ hx_lo_mem] at hfinv_lt
        have hle : x₀ - ε / 2 ≤ max a (x₀ - ε / 2) := le_max_right _ _
        linarith
      · have hx₀_eq : x₀ = a := le_antisymm (not_lt.mp hax) hx₀.1
        have hfa_mem : f a ∈ Set.Icc (f a) (f b) := by
          rw [← himg]; exact ⟨a, ⟨le_rfl, le_of_lt h⟩, rfl⟩
        have hfinv_le := hfinv_mono.monotoneOn hfa_mem hy_Icc hy_Icc.1
        rw [hleft a ⟨le_rfl, le_of_lt h⟩] at hfinv_le
        linarith
    have h_upper : finv y < x₀ + ε := by
      by_cases hxb : x₀ < b
      · have hδ₂_eq : δ₂ = f (min b (x₀ + ε / 2)) - y₀ := by simp [δ₂, hxb]
        have hx_hi_gt : x₀ < min b (x₀ + ε / 2) := lt_min hxb (by linarith)
        have hx_hi_mem : min b (x₀ + ε / 2) ∈ Set.Icc a b := ⟨hx₀.1.trans (le_of_lt hx_hi_gt), min_le_left _ _⟩
        have hfy : y < f (min b (x₀ + ε / 2)) := by linarith
        have hfx_hi_mem : f (min b (x₀ + ε / 2)) ∈ Set.Icc (f a) (f b) := by
          rw [← himg]; exact ⟨_, hx_hi_mem, rfl⟩
        have hfinv_lt := hfinv_mono hy_Icc hfx_hi_mem hfy
        rw [hleft _ hx_hi_mem] at hfinv_lt
        have hle : min b (x₀ + ε / 2) ≤ x₀ + ε / 2 := min_le_right _ _
        linarith
      · have hx₀_eq : x₀ = b := le_antisymm hx₀.2 (not_lt.mp hxb)
        have hfb_mem : f b ∈ Set.Icc (f a) (f b) := by
          rw [← himg]; exact ⟨b, ⟨le_of_lt h, le_rfl⟩, rfl⟩
        have hfinv_le := hfinv_mono.monotoneOn hy_Icc hfb_mem hy_Icc.2
        rw [hleft b ⟨le_of_lt h, le_rfl⟩] at hfinv_le
        linarith
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨finv, hfinv_cont, hfinv_mono, hfinv_img, hleft, hright⟩

/-- Example 9.8.4 -/
example {R :ℝ} (hR: R > 0) {n:ℕ} (hn: n > 0) : ∃ g : ℝ → ℝ, ∀ x ∈ Set.Icc 0 (R^n), (g x)^n = x := by
  set f : ℝ → ℝ := fun x ↦ x^n
  have hcont : ContinuousOn f (.Icc 0 R) := by fun_prop
  have hmono : StrictMonoOn f (.Icc 0 R) := by
    intro _ hx _ _ hxy; simp_all [f]
    apply pow_lt_pow_left₀ hxy <;> grind
  obtain ⟨ g, ⟨ _, _, _, _, hg⟩ ⟩ := (MonotoneOn.exist_inverse (by positivity) f hcont hmono).2
  simp only [f, zero_pow (by positivity)] at hg; use g

/-- Exercise 9.8.1 -/
theorem IsMaxOn.of_monotone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: MonotoneOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- [Exercise solution]
  refine ⟨b, ⟨le_of_lt h, le_rfl⟩, ?_⟩
  intro x hx
  exact hf hx ⟨le_of_lt h, le_rfl⟩ hx.2

theorem IsMaxOn.of_strictmono_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: StrictMonoOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- [Exercise solution]
  exact IsMaxOn.of_monotone_on_compact h hf.monotoneOn

theorem IsMaxOn.of_antitone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: AntitoneOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- [Exercise solution]
  refine ⟨a, ⟨le_rfl, le_of_lt h⟩, ?_⟩
  intro x hx
  exact hf ⟨le_rfl, le_of_lt h⟩ hx hx.1

theorem IsMaxOn.of_strictantitone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: StrictAntiOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- [Exercise solution]
  exact IsMaxOn.of_antitone_on_compact h hf.antitoneOn

theorem BddOn.of_monotone {a b:ℝ} {f:ℝ → ℝ} (hf: MonotoneOn f (.Icc a b)) :
  BddOn f (.Icc a b) := by
  -- [Exercise solution]
  use max |f a| |f b|
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have h1 : f a ≤ f x := hf ⟨le_rfl, hab⟩ hx hx.1
  have h2 : f x ≤ f b := hf hx ⟨hab, le_rfl⟩ hx.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (f a), le_max_left |f a| |f b|]
  · linarith [le_abs_self (f b), le_max_right |f a| |f b|]

theorem BddOn.of_antitone {a b:ℝ} {f:ℝ → ℝ} (hf: AntitoneOn f (.Icc a b)) :
  BddOn f (.Icc a b) := by
  -- [Exercise solution]
  use max |f a| |f b|
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have h1 : f x ≤ f a := hf ⟨le_rfl, hab⟩ hx hx.1
  have h2 : f b ≤ f x := hf hx ⟨hab, le_rfl⟩ hx.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (f b), le_max_right |f a| |f b|]
  · linarith [le_abs_self (f a), le_max_left |f a| |f b|]



/-- Exercise 9.8.2 -/
theorem no_strictmono_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: StrictMonoOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  -- [Exercise solution]
  let f : ℝ → ℝ := fun x ↦ if x ≤ 1 then x else x + 1
  have hf : StrictMonoOn f (.Icc 0 2) := by
    intro x _ y _ hxy
    dsimp [f]
    split_ifs with hx hy hy
    · exact hxy
    · linarith
    · linarith
    · linarith
  refine ⟨0, 2, by norm_num, f, hf, 2, ?_, ?_⟩
  · left
    dsimp [f]
    norm_num
  · rintro ⟨c, _, hfc⟩
    dsimp [f] at hfc
    split_ifs at hfc with hc <;> linarith

theorem no_monotone_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: MonotoneOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  -- [Exercise solution]
  obtain ⟨a, b, hab, f, hf, y, hy, hno⟩ := no_strictmono_intermediate_value
  exact ⟨a, b, hab, f, hf.monotoneOn, y, hy, hno⟩

theorem no_strictanti_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: StrictAntiOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  -- [Exercise solution]
  obtain ⟨a, b, hab, f, hf, y, hy, hno⟩ := no_strictmono_intermediate_value
  refine ⟨a, b, hab, (fun x ↦ -f x), ?_, -y, ?_, ?_⟩
  · intro x hx z hz hxz
    exact neg_lt_neg (hf hx hz hxz)
  · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨neg_le_neg h2, neg_le_neg h1⟩
    · left; exact ⟨neg_le_neg h2, neg_le_neg h1⟩
  · rintro ⟨c, hc, hfc⟩
    apply hno
    exact ⟨c, hc, by linarith⟩

theorem no_antitone_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: AntitoneOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  -- [Exercise solution]
  obtain ⟨a, b, hab, f, hf, y, hy, hno⟩ := no_strictanti_intermediate_value
  exact ⟨a, b, hab, f, hf.antitoneOn, y, hy, hno⟩

/-- Exercise 9.8.3 -/
theorem mono_of_continuous_inj {a b:ℝ} (h: a < b) {f:ℝ → ℝ}
  (hf: ContinuousOn f (.Icc a b))
  (hinj: Function.Injective (fun x: Set.Icc a b ↦ f x )) :
  StrictMonoOn f (.Icc a b) ∨ StrictAntiOn f (.Icc a b) := by
  -- [Exercise solution]
  have inj_mem : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f x = f y → x = y := by
    intro x hx y hy hxy
    have := @hinj ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact congrArg Subtype.val this
  have mono_of_lt : ∀ (g : ℝ → ℝ), ContinuousOn g (.Icc a b) →
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x = g y → x = y) →
      g a < g b → StrictMonoOn g (.Icc a b) := by
    intro g hg ginj hgab x hx y hy hxy
    by_contra! hle
    have hne : g x ≠ g y := fun heq ↦ ne_of_lt hxy (ginj x hx y hy heq)
    have hlt : g y < g x := lt_of_le_of_ne hle (Ne.symm hne)
    rcases lt_trichotomy (g x) (g b) with hxb | hxb | hxb
    · have hyb : y ≤ b := hy.2
      have hsub : Set.Icc y b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hy.1
      have ⟨c, hc, hgc⟩ := intermediate_value_Icc hyb (hg.mono hsub) ⟨le_of_lt hlt, le_of_lt hxb⟩
      have hc_mem : c ∈ Set.Icc a b := hsub hc
      have hcx : c = x := ginj c hc_mem x hx hgc
      linarith [hc.1]
    · have hxb_eq : x = b := ginj x hx b ⟨le_of_lt h, le_rfl⟩ hxb
      linarith [hy.2]
    · have hax : a ≤ x := hx.1
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      have ⟨c, hc, hgc⟩ := intermediate_value_Icc hax (hg.mono hsub) ⟨le_of_lt hgab, le_of_lt hxb⟩
      have hc_mem : c ∈ Set.Icc a b := hsub hc
      have hcb : c = b := ginj c hc_mem b ⟨le_of_lt h, le_rfl⟩ hgc
      linarith [hc.2, hy.2]
  have hab_ne : f a ≠ f b := fun heq ↦ ne_of_lt h (inj_mem a ⟨le_rfl, le_of_lt h⟩ b ⟨le_of_lt h, le_rfl⟩ heq)
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · left
    exact mono_of_lt f hf inj_mem hlt
  · right
    have hneg_mono : StrictMonoOn (fun x ↦ -f x) (.Icc a b) := by
      apply mono_of_lt (fun x ↦ -f x) hf.neg
      · intro x hx y hy hxy
        exact inj_mem x hx y hy (neg_inj.mp hxy)
      · linarith
    intro x hx y hy hxy
    have := hneg_mono hx hy hxy
    linarith

/-- Exercise 9.8.4 (without continuity) -/
def MonotoneOn.exist_inverse_without_continuity :
    Decidable (∀ (a b : ℝ) (_ : a < b) (f : ℝ → ℝ) (_ : StrictMonoOn f (.Icc a b)),
      f '' (.Icc a b) = .Icc (f a) (f b) ∧
      ∃ finv : ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
        finv '' (.Icc (f a) (f b)) = .Icc a b ∧
        (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
        ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y) := by
  -- [Exercise solution]
  -- apply isFalse: strict mono alone doesn't guarantee a continuous inverse
  apply isFalse
  intro H
  obtain ⟨a, b, hab, f, hf, y, hy, hno⟩ := no_strictmono_intermediate_value
  have himg := (H a b hab f hf).1
  have hy_img : y ∈ f '' (.Icc a b) := by
    rw [himg]
    rcases hy with h1 | h2
    · exact h1
    · have hfab : f a ≤ f b := hf.monotoneOn ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
      have hfeq : f a = f b := le_antisymm hfab (h2.1.trans h2.2)
      rw [← hfeq] at h2 ⊢
      exact h2
  obtain ⟨c, hc, hfc⟩ := hy_img
  exact hno ⟨c, hc, hfc⟩

/-- Exercise 9.8.4 (without strict monotonicity) -/
def MonotoneOn.exist_inverse_without_strictmono :
    Decidable (∀ (a b : ℝ) (_ : a < b) (f : ℝ → ℝ) (_ : ContinuousOn f (.Icc a b))
        (_ : MonotoneOn f (.Icc a b)),
      f '' (.Icc a b) = .Icc (f a) (f b) ∧
      ∃ finv : ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
        finv '' (.Icc (f a) (f b)) = .Icc a b ∧
        (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
        ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y) := by
  -- [Exercise solution]
  -- apply isFalse: e.g. a constant monotone f on [a,b] has no strict inverse
  apply isFalse
  intro H
  let f : ℝ → ℝ := fun _ ↦ 0
  have hcont : ContinuousOn f (.Icc 0 1) := continuousOn_const
  have hmono : MonotoneOn f (.Icc 0 1) := fun _ _ _ _ _ ↦ le_rfl
  obtain ⟨finv, _, _, _, hleft, _⟩ := (H 0 1 (by norm_num) f hcont hmono).2
  have h0 : finv (f 0) = 0 := hleft 0 ⟨le_rfl, by norm_num⟩
  have h1 : finv (f 1) = 1 := hleft 1 ⟨by norm_num, le_rfl⟩
  dsimp [f] at h0 h1
  linarith


/-
Exercise 9.8.4: state and prove an analogue of `MonotoneOn.exist_inverse` for `Antitone`
functions.
-/
-- theorem AntitoneOn.exist_inverse {a b:ℝ} (h: a < b) (f: ℝ → ℝ) (hcont: ContinuousOn f (.Icc a b)) (hmono: StrictAntiOn f (.Icc a b)) : sorry := by sorry

/-- An equivalence between the natural numbers and the rationals. -/
noncomputable abbrev q_9_8_5 : ℕ ≃ ℚ := nonempty_equiv_of_countable.some

noncomputable abbrev g_9_8_5 : ℚ → ℝ := fun q ↦ (2:ℝ)^(-q_9_8_5.symm q:ℤ)

noncomputable abbrev f_9_8_5 : ℝ → ℝ := fun x ↦ ∑' r : {r:ℚ // (r:ℝ) < x}, g_9_8_5 r

/-- Exercise 9.8.5(a) -/
theorem StrictMonoOn.of_f_9_8_5 : StrictMonoOn f_9_8_5 .univ := by
  -- [Exercise solution]
  have hg_pos : ∀ r : ℚ, 0 < g_9_8_5 r := fun r ↦ zpow_pos (by norm_num) _
  have hg_sum : Summable g_9_8_5 := by
    have hnat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hnat' : Summable (fun n : ℕ ↦ g_9_8_5 (q_9_8_5 n)) := by
      refine hnat.congr fun n ↦ ?_
      simp [g_9_8_5, zpow_neg]
    exact (Equiv.summable_iff q_9_8_5).mp hnat'
  intro x _ y _ hxy
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  have hfx_eq : f_9_8_5 x = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < x} g_9_8_5 r :=
    tsum_subtype {r : ℚ | (r : ℝ) < x} g_9_8_5
  have hfy_eq : f_9_8_5 y = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < y} g_9_8_5 r :=
    tsum_subtype {r : ℚ | (r : ℝ) < y} g_9_8_5
  rw [hfx_eq, hfy_eq]
  apply Summable.tsum_lt_tsum (i := q)
  · intro r
    by_cases hrx : (r : ℝ) < x
    · have hry : (r : ℝ) < y := hrx.trans hxy
      simp [hrx, hry]
    · by_cases hry : (r : ℝ) < y
      · simp [hrx, hry]
      · simp [hrx, hry]
  · simp [not_lt_of_gt hxq, hqy]
  · exact hg_sum.indicator _
  · exact hg_sum.indicator _

/-- Exercise 9.8.5(b) -/
theorem ContinuousAt.of_f_9_8_5' (r:ℚ) : ¬ ContinuousAt f_9_8_5 r := by
  -- [Exercise solution]
  intro hcont
  have hg_pos : 0 < g_9_8_5 r := zpow_pos (by norm_num) _
  have hg_sum : Summable g_9_8_5 := by
    have hnat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hnat' : Summable (fun n : ℕ ↦ g_9_8_5 (q_9_8_5 n)) := by
      refine hnat.congr fun n ↦ ?_
      simp [g_9_8_5, zpow_neg]
    exact (Equiv.summable_iff q_9_8_5).mp hnat'
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (g_9_8_5 r) hg_pos
  let x : ℝ := (r : ℝ) + δ / 2
  have hdist : dist x (r : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_pos (by dsimp [x]; linarith)]
    dsimp [x]
    linarith
  have hfx_close := hclose hdist
  rw [Real.dist_eq] at hfx_close
  have hgap : f_9_8_5 r + g_9_8_5 r ≤ f_9_8_5 x := by
    have hfr_eq : f_9_8_5 r = ∑' q : ℚ, Set.indicator {q : ℚ | (q : ℝ) < r} g_9_8_5 q :=
      tsum_subtype {q : ℚ | (q : ℝ) < r} g_9_8_5
    have hfx_eq : f_9_8_5 x = ∑' q : ℚ, Set.indicator {q : ℚ | (q : ℝ) < x} g_9_8_5 q :=
      tsum_subtype {q : ℚ | (q : ℝ) < x} g_9_8_5
    have hgr_eq : g_9_8_5 r = ∑' q : ℚ, Set.indicator ({r} : Set ℚ) g_9_8_5 q := by
      rw [tsum_eq_single r (fun q hq ↦ Set.indicator_of_notMem hq _),
          Set.indicator_of_mem (Set.mem_singleton r)]
    rw [hfr_eq, hfx_eq, hgr_eq, ← Summable.tsum_add (hg_sum.indicator _) (hg_sum.indicator _)]
    apply Summable.tsum_le_tsum
    · intro q
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hqr : q = r
      · subst hqr
        have hrx : (q : ℝ) < x := by dsimp [x]; linarith
        simp [hrx]
      · by_cases hql : (q : ℝ) < r
        · have hqx : (q : ℝ) < x := by dsimp [x]; linarith
          simp [hqr, hql, hqx]
        · by_cases hqx : (q : ℝ) < x
          · simp [hqr, hql, hqx]
          · simp [hqr, hql, hqx]
    · exact (hg_sum.indicator _).add (hg_sum.indicator _)
    · exact hg_sum.indicator _
  have hlt := (abs_lt.mp hfx_close).2
  linarith

/-- Exercise 9.8.5(c) -/
theorem ContinuousAt.of_f_9_8_5 {x:ℝ} (hx: ¬ ∃ r:ℚ, x = r) : ContinuousAt f_9_8_5 x := by
  -- [Exercise solution]
  have hg_sum : Summable g_9_8_5 := by
    have hnat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hnat' : Summable (fun n : ℕ ↦ g_9_8_5 (q_9_8_5 n)) := by
      refine hnat.congr fun n ↦ ?_
      simp [g_9_8_5, zpow_neg]
    exact (Equiv.summable_iff q_9_8_5).mp hnat'
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g_9_8_5 (q_9_8_5 n))
      Filter.atTop (nhds (∑' n : ℕ, g_9_8_5 (q_9_8_5 n))) :=
    ((Equiv.summable_iff q_9_8_5).mpr hg_sum).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  have htail : ∑' n : ℕ, g_9_8_5 (q_9_8_5 n) - ∑ n ∈ Finset.range N, g_9_8_5 (q_9_8_5 n) < ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (abs_lt.mp hdist).2
  let Q : Finset ℚ := (Finset.range N).image q_9_8_5
  have hQ_sum : ∑ r ∈ Q, g_9_8_5 r = ∑ n ∈ Finset.range N, g_9_8_5 (q_9_8_5 n) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact q_9_8_5.injective hab
  have hQ_tsum : ∑' r : ℚ, g_9_8_5 r = ∑' n : ℕ, g_9_8_5 (q_9_8_5 n) :=
    (Equiv.tsum_eq q_9_8_5 g_9_8_5).symm
  have hQ_compl : ∑' r : ℚ, Set.indicator (Q : Set ℚ)ᶜ g_9_8_5 r < ε := by
    have h_eq : g_9_8_5 = fun r ↦
        Set.indicator (Q : Set ℚ) g_9_8_5 r + Set.indicator (Q : Set ℚ)ᶜ g_9_8_5 r := by
      ext r
      by_cases hr : r ∈ Q <;> simp [hr]
    have hsplit : ∑' r : ℚ, g_9_8_5 r =
        (∑' r : ℚ, Set.indicator (Q : Set ℚ) g_9_8_5 r) +
        ∑' r : ℚ, Set.indicator (Q : Set ℚ)ᶜ g_9_8_5 r := by
      conv_lhs => rw [h_eq]
      exact Summable.tsum_add (hg_sum.indicator _) (hg_sum.indicator _)
    have hQ_fin : ∑' r : ℚ, Set.indicator (Q : Set ℚ) g_9_8_5 r = ∑ r ∈ Q, g_9_8_5 r := by
      rw [tsum_eq_sum (s := Q) (fun r hr ↦ Set.indicator_of_notMem hr _)]
      exact Finset.sum_congr rfl fun r hr ↦ Set.indicator_of_mem hr _
    linarith
  have hδ_all : ∀ S : Finset ℚ, ∃ δ > 0, ∀ r ∈ S, δ ≤ |x - (r : ℝ)| := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨δ, hδ, hs⟩ := ih
      have hne : x ≠ (a : ℝ) := fun heq ↦ hx ⟨a, heq⟩
      have ha_pos : 0 < |x - (a : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      refine ⟨min δ |x - (a : ℝ)|, lt_min hδ ha_pos, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs r hrs)
  obtain ⟨δ, hδ, hQ_dist⟩ := hδ_all Q
  refine ⟨δ, hδ, ?_⟩
  intro y hy_dist
  rw [Real.dist_eq] at hy_dist ⊢
  have h_agree : ∀ r ∈ Q, ((r : ℝ) < y ↔ (r : ℝ) < x) := by
    intro r hrQ
    have hxr := hQ_dist r hrQ
    have hne : x ≠ (r : ℝ) := fun heq ↦ hx ⟨r, heq⟩
    have hyx := abs_lt.mp hy_dist
    constructor <;> intro hlt
    · by_contra! hle
      have hlt_x : x < (r : ℝ) := lt_of_le_of_ne hle hne
      have habs : |x - (r : ℝ)| = -(x - (r : ℝ)) := abs_of_neg (sub_neg.mpr hlt_x)
      linarith
    · have habs : |x - (r : ℝ)| = x - (r : ℝ) := abs_of_pos (sub_pos.mpr hlt)
      linarith
  have hdiff_bound : ∀ u v : ℝ, (∀ r ∈ Q, (r : ℝ) < u ↔ (r : ℝ) < v) →
      f_9_8_5 v - f_9_8_5 u ≤ ∑' r : ℚ, Set.indicator (Q : Set ℚ)ᶜ g_9_8_5 r := by
    intro u v huv_agree
    have hfu_eq : f_9_8_5 u = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < u} g_9_8_5 r :=
      tsum_subtype {r : ℚ | (r : ℝ) < u} g_9_8_5
    have hfv_eq : f_9_8_5 v = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < v} g_9_8_5 r :=
      tsum_subtype {r : ℚ | (r : ℝ) < v} g_9_8_5
    rw [hfv_eq, hfu_eq, ← Summable.tsum_sub (hg_sum.indicator _) (hg_sum.indicator _)]
    apply Summable.tsum_le_tsum
    · intro r
      by_cases hrQ : r ∈ Q
      · have heq := huv_agree r hrQ
        by_cases hru : (r : ℝ) < u
        · have hrv : (r : ℝ) < v := heq.mp hru
          simp [hru, hrv, hrQ]
        · have hrv : ¬ (r : ℝ) < v := fun h ↦ hru (heq.mpr h)
          simp [hru, hrv, hrQ]
      · by_cases hru : (r : ℝ) < u <;> by_cases hrv : (r : ℝ) < v <;>
          simp [hru, hrv, hrQ]
    · exact (hg_sum.indicator _).sub (hg_sum.indicator _)
    · exact hg_sum.indicator _
  have hmono : MonotoneOn f_9_8_5 .univ := StrictMonoOn.of_f_9_8_5.monotoneOn
  rcases le_total y x with hyx | hxy
  · have hfy_le : f_9_8_5 y ≤ f_9_8_5 x := hmono (Set.mem_univ y) (Set.mem_univ x) hyx
    rw [abs_of_nonpos (sub_nonpos.mpr hfy_le), neg_sub]
    exact (hdiff_bound y x h_agree).trans_lt hQ_compl
  · have hfx_le : f_9_8_5 x ≤ f_9_8_5 y := hmono (Set.mem_univ x) (Set.mem_univ y) hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hfx_le)]
    exact (hdiff_bound x y (fun r hr ↦ (h_agree r hr).symm)).trans_lt hQ_compl

end Chapter9
