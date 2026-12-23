module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Set.UnorderedInterval

@[expose] public section

/-! # Flow box over a chart box from coordinate flows

Pure topology, no manifold API.

Setting: `f : X → Y` continuous, `c : PartialEquiv Y E'` continuous on its open source, a basis
`b` of the finite-dimensional real normed space `E'`, and for each `i` a continuous flow `φ i` on
`X` (`φ i 0 = id`, `φ i (s + t) = φ i s ∘ φ i t`) whose chart image `c ∘ f` moves along the line in
direction `b i` while it stays in the ball `ball (c y) r`. Then
`exists_preimageHomeomorph_of_flows` gives an open `U ∋ y` and a homeomorphism
`f ⁻¹' U ≃ₜ U × f ⁻¹' {y}` over `U`.

Construction. Write `τ u = b.equivFunL (c u - c y)` for the coordinates of `c u` around `c y` and
`U = {u ∈ c.source | ∑ j, |τ u j| * ‖b j‖ < r}`. The inverse map sends `(u, x₀)` to
`φ 0 (τ u 0) (φ 1 (τ u 1) (⋯ x₀))` (`Fin.foldr`), the map itself sends `z` to
`(f z, ⋯ φ 1 (-τ (f z) 1) (φ 0 (-τ (f z) 0) z))` (`Fin.foldl`). Every intermediate chart point has
coordinates `s` with `|s j| ≤ |τ u j|`, so it lies in the ball (`add_sum_smul_mem_ball`), which is
what the line hypothesis needs (`foldr_line`, `foldl_line`). The two composites are inverse
(`foldl_foldr`, `foldr_foldl`) and jointly continuous (`continuous_foldr`, `continuous_foldl`).
Consumer: `exists_preimageHomeomorph_of_isSubmersion_of_isProperMap`. -/

noncomputable section

open Set

namespace HodgeLean.Foundations.Library.Families.FlowBoxHomeomorph

/-- A point of the segment `[0, τ]` is at most `|τ|` in absolute value.
Source: `Set.mem_uIcc` (Mathlib), elementary. -/
theorem abs_le_abs_of_mem_uIcc_zero {s τ : ℝ} (hs : s ∈ uIcc 0 τ) : |s| ≤ |τ| := by
  rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

/-- For `s` in the segment `[0, -a]`, the point `a + s` lies between `0` and `a`.
Source: `Set.mem_uIcc` (Mathlib), elementary. -/
theorem abs_add_le_abs_of_mem_uIcc_neg {s a : ℝ} (hs : s ∈ uIcc 0 (-a)) : |a + s| ≤ |a| := by
  rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonpos (by linarith : a + s ≤ 0), abs_of_nonpos (by linarith : a ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ a + s), abs_of_nonneg (by linarith : 0 ≤ a)]
    linarith

/-- **Box in a ball.** If `∑ j, |t j| * ‖v j‖ < r`, then every `x₀ + ∑ j, s j • v j` with
`|s j| ≤ |t j|` lies in `ball x₀ r`.
Source: `norm_sum_le`, `norm_smul` (Mathlib), triangle inequality. -/
theorem add_sum_smul_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : Fin m → E) (x₀ : E) {r : ℝ} (t s : Fin m → ℝ) (ht : ∑ j, |t j| * ‖v j‖ < r)
    (hs : ∀ j, |s j| ≤ |t j|) : x₀ + ∑ j, s j • v j ∈ Metric.ball x₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  calc ‖∑ j, s j • v j‖ ≤ ∑ j, ‖s j • v j‖ := norm_sum_le _ _
    _ = ∑ j, |s j| * ‖v j‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |t j| * ‖v j‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hs j) (norm_nonneg _)
    _ < r := ht

/-- The composite `(t, x) ↦ φ 0 (t 0) (φ 1 (t 1) (⋯ (φ (m-1) (t (m-1)) x)))` of jointly continuous
maps is jointly continuous.
Source: `Fin.foldr_succ` (Lean core), `Continuous.comp` (Mathlib). -/
theorem continuous_foldr {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (φ : Fin m → ℝ → X → X), (∀ i, Continuous (fun p : ℝ × X ↦ φ i p.1 p.2)) →
      Continuous (fun p : (Fin m → ℝ) × X ↦ Fin.foldr m (fun i x ↦ φ i (p.1 i) x) p.2)
  | 0, _, _ => by
    simp only [Fin.foldr_zero]
    exact continuous_snd
  | m + 1, φ, hφ => by
    simp only [Fin.foldr_succ]
    have ih := continuous_foldr (fun i : Fin m ↦ φ i.succ) (fun i ↦ hφ i.succ)
    have h0 : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦ p.1 0 :=
      (continuous_apply (0 : Fin (m + 1))).comp continuous_fst
    have h3 : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦ ((fun i : Fin m ↦ p.1 i.succ), p.2) := by
      refine Continuous.prodMk (continuous_pi fun i ↦ ?_) continuous_snd
      exact (continuous_apply i.succ).comp continuous_fst
    have h4 : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦
        Fin.foldr m (fun i x ↦ φ i.succ (p.1 i.succ) x) p.2 := ih.comp h3
    have hg : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦
        (p.1 0, Fin.foldr m (fun i x ↦ φ i.succ (p.1 i.succ) x) p.2) := h0.prodMk h4
    exact (hφ 0).comp hg

/-- The composite `(t, x) ↦ φ (m-1) (-t (m-1)) (⋯ (φ 0 (-t 0) x))` of jointly continuous maps is
jointly continuous.
Source: `Fin.foldl_succ` (Lean core), `Continuous.comp` (Mathlib). -/
theorem continuous_foldl {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (φ : Fin m → ℝ → X → X), (∀ i, Continuous (fun p : ℝ × X ↦ φ i p.1 p.2)) →
      Continuous (fun p : (Fin m → ℝ) × X ↦ Fin.foldl m (fun x i ↦ φ i (-p.1 i) x) p.2)
  | 0, _, _ => by
    simp only [Fin.foldl_zero]
    exact continuous_snd
  | m + 1, φ, hφ => by
    simp only [Fin.foldl_succ]
    have ih := continuous_foldl (fun i : Fin m ↦ φ i.succ) (fun i ↦ hφ i.succ)
    have ha : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦ -p.1 0 :=
      Continuous.neg ((continuous_apply (0 : Fin (m + 1))).comp continuous_fst)
    have hb : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦ (-p.1 0, p.2) :=
      ha.prodMk continuous_snd
    have h0 : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦ φ 0 (-p.1 0) p.2 := (hφ 0).comp hb
    have h3 : Continuous fun p : (Fin (m + 1) → ℝ) × X ↦
        ((fun i : Fin m ↦ p.1 i.succ), φ 0 (-p.1 0) p.2) := by
      refine Continuous.prodMk (continuous_pi fun i ↦ ?_) h0
      exact (continuous_apply i.succ).comp continuous_fst
    exact ih.comp h3

/-- For flows (`φ i 0 = id`, `φ i (s + t) = φ i s ∘ φ i t`), the `Fin.foldl` composite with times
`-t` undoes the `Fin.foldr` composite with times `t`.
Source: `Fin.foldr_succ`, `Fin.foldl_succ` (Lean core), induction on `m`. -/
theorem foldl_foldr {X : Type*} :
    ∀ {m : ℕ} (φ : Fin m → ℝ → X → X), (∀ i x, φ i 0 x = x) →
      (∀ i s t x, φ i (s + t) x = φ i s (φ i t x)) → ∀ (t : Fin m → ℝ) (x : X),
      Fin.foldl m (fun x i ↦ φ i (-t i) x) (Fin.foldr m (fun i x ↦ φ i (t i) x) x) = x
  | 0, _, _, _, _, x => by
    rw [Fin.foldr_zero, Fin.foldl_zero]
  | m + 1, φ, h0, hadd, t, x => by
    simp only [Fin.foldr_succ, Fin.foldl_succ]
    rw [← hadd, neg_add_cancel, h0]
    exact foldl_foldr (fun i : Fin m ↦ φ i.succ) (fun i ↦ h0 i.succ) (fun i ↦ hadd i.succ)
      (fun i ↦ t i.succ) x

/-- For flows, the `Fin.foldr` composite with times `t` undoes the `Fin.foldl` composite with times
`-t`.
Source: `Fin.foldr_succ`, `Fin.foldl_succ` (Lean core), induction on `m`. -/
theorem foldr_foldl {X : Type*} :
    ∀ {m : ℕ} (φ : Fin m → ℝ → X → X), (∀ i x, φ i 0 x = x) →
      (∀ i s t x, φ i (s + t) x = φ i s (φ i t x)) → ∀ (t : Fin m → ℝ) (x : X),
      Fin.foldr m (fun i x ↦ φ i (t i) x) (Fin.foldl m (fun x i ↦ φ i (-t i) x) x) = x
  | 0, _, _, _, _, x => by
    rw [Fin.foldr_zero, Fin.foldl_zero]
  | m + 1, φ, h0, hadd, t, x => by
    simp only [Fin.foldr_succ, Fin.foldl_succ]
    rw [foldr_foldl (fun i : Fin m ↦ φ i.succ) (fun i ↦ h0 i.succ) (fun i ↦ hadd i.succ)
      (fun i ↦ t i.succ) (φ 0 (-t 0) x), ← hadd, add_neg_cancel, h0]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Line law of the `Fin.foldr` composite.** Let each map `φ i τ` keep a predicate `P` and move
`g` by `τ • v i` whenever the segment `g x + [0, τ] • v i` lies in `D`. If every point
`g x + ∑ j, s j • v j` with `|s j| ≤ |t j|` lies in `D`, the composite
`φ 0 (t 0) ∘ ⋯ ∘ φ (m-1) (t (m-1))` keeps `P` at `x` and moves `g x` by `∑ j, t j • v j`.
Source: `Fin.foldr_succ` (Lean core), induction on `m`. -/
theorem foldr_line {X : Type*} (P : X → Prop) (g : X → E) (D : Set E) :
    ∀ {m : ℕ} (v : Fin m → E) (φ : Fin m → ℝ → X → X),
      (∀ i x τ, P x → (∀ s ∈ uIcc 0 τ, g x + s • v i ∈ D) →
        P (φ i τ x) ∧ g (φ i τ x) = g x + τ • v i) →
      ∀ (t : Fin m → ℝ) (x : X), P x →
        (∀ s : Fin m → ℝ, (∀ j, |s j| ≤ |t j|) → g x + ∑ j, s j • v j ∈ D) →
        P (Fin.foldr m (fun i x ↦ φ i (t i) x) x) ∧
          g (Fin.foldr m (fun i x ↦ φ i (t i) x) x) = g x + ∑ j, t j • v j
  | 0, _, _, _, _, x, hx, _ => by
    rw [Fin.foldr_zero, Fin.sum_univ_zero, add_zero]
    exact ⟨hx, rfl⟩
  | m + 1, v, φ, hline, t, x, hx, hbox => by
    have ih := foldr_line P g D (fun i : Fin m ↦ v i.succ) (fun i ↦ φ i.succ)
      (fun i ↦ hline i.succ) (fun i ↦ t i.succ) x hx (fun s hs ↦ by
        have h := hbox (Fin.cons 0 s)
          (Fin.forall_fin_succ.2 ⟨by simp, fun j ↦ by simpa using hs j⟩)
        simpa [Fin.sum_univ_succ] using h)
    have hP : P (Fin.foldr m (fun i x ↦ φ i.succ (t i.succ) x) x) := ih.1
    have hg : g (Fin.foldr m (fun i x ↦ φ i.succ (t i.succ) x) x) =
        g x + ∑ j : Fin m, t j.succ • v j.succ := ih.2
    have key := hline 0 (Fin.foldr m (fun i x ↦ φ i.succ (t i.succ) x) x) (t 0) hP
      (fun s hs ↦ by
        have h := hbox (Fin.cons s fun i ↦ t i.succ)
          (Fin.forall_fin_succ.2
            ⟨by simpa using abs_le_abs_of_mem_uIcc_zero hs, fun j ↦ by simp⟩)
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
        rw [hg]
        convert h using 1
        abel)
    rw [Fin.foldr_succ]
    refine ⟨key.1, ?_⟩
    rw [key.2, hg, Fin.sum_univ_succ]
    abel

/-- **Line law of the `Fin.foldl` composite.** With the same line hypothesis on the maps `φ i τ`, if
`g z = w + ∑ j, t j • v j` and every point `w + ∑ j, s j • v j` with `|s j| ≤ |t j|` lies in `D`,
the composite `φ (m-1) (-t (m-1)) ∘ ⋯ ∘ φ 0 (-t 0)` keeps `P` at `z` and moves `g z` back to `w`.
Source: `Fin.foldl_succ` (Lean core), induction on `m`. -/
theorem foldl_line {X : Type*} (P : X → Prop) (g : X → E) (D : Set E) :
    ∀ {m : ℕ} (v : Fin m → E) (φ : Fin m → ℝ → X → X),
      (∀ i x τ, P x → (∀ s ∈ uIcc 0 τ, g x + s • v i ∈ D) →
        P (φ i τ x) ∧ g (φ i τ x) = g x + τ • v i) →
      ∀ (t : Fin m → ℝ) (w : E) (z : X), P z → g z = w + ∑ j, t j • v j →
        (∀ s : Fin m → ℝ, (∀ j, |s j| ≤ |t j|) → w + ∑ j, s j • v j ∈ D) →
        P (Fin.foldl m (fun x i ↦ φ i (-t i) x) z) ∧
          g (Fin.foldl m (fun x i ↦ φ i (-t i) x) z) = w
  | 0, _, _, _, _, w, z, hz, hgz, _ => by
    rw [Fin.sum_univ_zero, add_zero] at hgz
    rw [Fin.foldl_zero]
    exact ⟨hz, hgz⟩
  | m + 1, v, φ, hline, t, w, z, hz, hgz, hbox => by
    have key := hline 0 z (-t 0) hz (fun s hs ↦ by
      have h := hbox (Fin.cons (t 0 + s) fun i ↦ t i.succ)
        (Fin.forall_fin_succ.2
          ⟨by simpa using abs_add_le_abs_of_mem_uIcc_neg hs, fun j ↦ by simp⟩)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
      rw [hgz, Fin.sum_univ_succ]
      convert h using 1
      rw [add_smul]
      abel)
    have hg' : g (φ 0 (-t 0) z) = w + ∑ j : Fin m, t j.succ • v j.succ := by
      rw [key.2, hgz, Fin.sum_univ_succ, neg_smul]
      abel
    rw [Fin.foldl_succ]
    exact foldl_line P g D (fun i : Fin m ↦ v i.succ) (fun i ↦ φ i.succ) (fun i ↦ hline i.succ)
      (fun i ↦ t i.succ) w (φ 0 (-t 0) z) key.1 hg' (fun s hs ↦ by
        have h := hbox (Fin.cons 0 s)
          (Fin.forall_fin_succ.2 ⟨by simp, fun j ↦ by simpa using hs j⟩)
        simpa [Fin.sum_univ_succ] using h)

end HodgeLean.Foundations.Library.Families.FlowBoxHomeomorph

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Flow box over a chart box (unit H).** Let `f : X → Y` be continuous, `c` a partial
equivalence `Y → E'` continuous on its open source `∋ y`, `b` a basis of `E'`, and `φ i` (one for
each `i`) jointly continuous flows on `X` whose chart image `c ∘ f` follows the line
`c (f x) + t • b i` as long as that line stays in `ball (c y) r`. Then over some open `U ∋ y` the
map `f` is a product: `f ⁻¹' U ≃ₜ U × f ⁻¹' {y}` over `U`.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §9.1.1, proof of
Theorem 9.3 (flows of lifted coordinate fields; citation not checked against the text). -/
theorem exists_preimageHomeomorph_of_flows
    {X Y E' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (f : X → Y) (hf : Continuous f) (c : PartialEquiv Y E') (hcs : IsOpen c.source)
    (hc : ContinuousOn c c.source) (y : Y) (hy : y ∈ c.source) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E') (φ : Fin n → ℝ → X → X)
    (hφc : ∀ i, Continuous (fun p : ℝ × X ↦ φ i p.1 p.2))
    (hφ0 : ∀ i x, φ i 0 x = x)
    (hφadd : ∀ i s t x, φ i (s + t) x = φ i s (φ i t x))
    (hφline : ∀ i x t, f x ∈ c.source →
      (∀ s ∈ uIcc 0 t, c (f x) + s • b i ∈ Metric.ball (c y) r) →
      f (φ i t x) ∈ c.source ∧ c (f (φ i t x)) = c (f x) + t • b i) :
    ∃ (U : Set Y) (_ : IsOpen U) (_ : y ∈ U) (Φ : f ⁻¹' U ≃ₜ U × f ⁻¹' {y}),
      ∀ z, ((Φ z).1 : Y) = f z := by
  -- coordinates of `c u` in the basis `b`, centred at `c y`
  let τ : Y → Fin n → ℝ := fun u ↦ b.equivFunL (c u - c y)
  have hτsum : ∀ u, c y + ∑ j, τ u j • b j = c u := fun u ↦ by
    simp only [τ, Module.Basis.equivFunL_apply, Module.Basis.sum_repr, add_sub_cancel]
  let U : Set Y := c.source ∩ c ⁻¹' {v | ∑ j, |b.equivFunL (v - c y) j| * ‖b j‖ < r}
  have hcont : Continuous fun v : E' ↦ ∑ j, |b.equivFunL (v - c y) j| * ‖b j‖ :=
    continuous_finsetSum _ fun j _ ↦
      (continuous_abs.comp ((continuous_apply j).comp
        (b.equivFunL.continuous.comp (continuous_id.sub continuous_const)))).mul continuous_const
  have hU : IsOpen U := hc.isOpen_inter_preimage hcs (isOpen_lt hcont continuous_const)
  have hyU : y ∈ U := ⟨hy, by simpa using hr⟩
  -- the `Fin.foldr` composite lands over `u`
  have hT : ∀ u ∈ U, ∀ x₀ : X, f x₀ = y →
      f (Fin.foldr n (fun i x ↦ φ i (τ u i) x) x₀) = u := by
    intro u hu x₀ hx₀
    have h := FlowBoxHomeomorph.foldr_line (fun x ↦ f x ∈ c.source) (fun x ↦ c (f x))
      (Metric.ball (c y) r) b φ hφline (τ u) x₀ (show f x₀ ∈ c.source by rw [hx₀]; exact hy)
      (fun s hs ↦ show c (f x₀) + _ ∈ _ by
        rw [hx₀]
        exact FlowBoxHomeomorph.add_sum_smul_mem_ball b (c y) (τ u) s hu.2 hs)
    have h2 : c (f (Fin.foldr n (fun i x ↦ φ i (τ u i) x) x₀)) = c (f x₀) + ∑ j, τ u j • b j :=
      h.2
    exact c.injOn h.1 hu.1 (h2.trans (by rw [hx₀, hτsum]))
  -- the `Fin.foldl` composite lands in the fibre over `y`
  have hS : ∀ z : X, f z ∈ U → f (Fin.foldl n (fun x i ↦ φ i (-τ (f z) i) x) z) = y := by
    intro z hz
    have h := FlowBoxHomeomorph.foldl_line (fun x ↦ f x ∈ c.source) (fun x ↦ c (f x))
      (Metric.ball (c y) r) b φ hφline (τ (f z)) (c y) z hz.1 (hτsum (f z)).symm
      (fun s hs ↦ FlowBoxHomeomorph.add_sum_smul_mem_ball b (c y) (τ (f z)) s hz.2 hs)
    exact c.injOn h.1 hy h.2
  have hτU : Continuous fun u : U ↦ τ u :=
    b.equivFunL.continuous.comp
      ((hc.comp_continuous continuous_subtype_val fun u ↦ u.2.1).sub continuous_const)
  have hτf : Continuous fun z : f ⁻¹' U ↦ τ (f z) :=
    b.equivFunL.continuous.comp
      ((hc.comp_continuous (hf.comp continuous_subtype_val) fun z ↦ z.2.1).sub continuous_const)
  have hTU : ∀ p : U × f ⁻¹' {y}, f (Fin.foldr n (fun i x ↦ φ i (τ p.1 i) x) p.2) ∈ U := by
    intro p
    rw [hT p.1 p.1.2 p.2 p.2.2]
    exact p.1.2
  refine ⟨U, hU, hyU,
    { toFun := fun z ↦ (⟨f z, z.2⟩, ⟨Fin.foldl n (fun x i ↦ φ i (-τ (f z) i) x) z, hS z z.2⟩)
      invFun := fun p ↦ ⟨Fin.foldr n (fun i x ↦ φ i (τ p.1 i) x) p.2, hTU p⟩
      left_inv := fun z ↦ Subtype.ext (FlowBoxHomeomorph.foldr_foldl φ hφ0 hφadd (τ (f z)) z)
      right_inv := fun p ↦ by
        have h := hT p.1 p.1.2 p.2 p.2.2
        refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
        show Fin.foldl n (fun x i ↦ φ i (-τ (f (Fin.foldr n (fun i x ↦ φ i (τ p.1 i) x) p.2)) i) x)
          (Fin.foldr n (fun i x ↦ φ i (τ p.1 i) x) p.2) = p.2
        rw [h]
        exact FlowBoxHomeomorph.foldl_foldr φ hφ0 hφadd (τ p.1) p.2
      continuous_toFun :=
        ((hf.comp continuous_subtype_val).subtype_mk _).prodMk
          (((FlowBoxHomeomorph.continuous_foldl φ hφc).comp
            (hτf.prodMk continuous_subtype_val)).subtype_mk _)
      continuous_invFun :=
        ((FlowBoxHomeomorph.continuous_foldr φ hφc).comp
          ((hτU.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _ },
    fun z ↦ rfl⟩

end HodgeLean.Foundations.Library.Families.EhresmannFlow
