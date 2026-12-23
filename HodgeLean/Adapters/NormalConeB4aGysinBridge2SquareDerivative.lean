module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2DifferentialComparison

@[expose] public section

/-! # Reformulated bridge of A3-B4a: functions with zero differential

On a complex scheme smooth of relative dimension `d`, a regular function vanishing at a complex
point whose analytic derivative in the chart at the point vanishes has its germ in the square of
the maximal ideal: the chart coordinates are regular functions generating the maximal ideal, and
the derivative of `∑ bₖ (xₖ − cₖ)` at the point is `∑ bₖ(x) dxₖ`. Source: Serre, *Géométrie
algébrique et géométrie analytique*, §2; Matsumura, *Commutative Ring Theory*, Theorem 14.2. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Point Topology Filter

set_option backward.isDefEq.respectTransparency false in
/-- A regular function vanishing at a point with zero analytic derivative in the chart at the point
has germ in the square of the maximal ideal. -/
theorem a3b4g_germ_mem_sq_of_fderiv_eq_zero
    (X : Over (Spec (CommRingCat.of ℂ))) {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [LocallyOfFiniteType X.hom] (x : ComplexPoint X) (W : X.left.Opens)
    (hxW : x.underlying ∈ W) (f : Γ(X.left, W)) (hf0 : evaluate W f x = 0)
    (hd : fderiv ℂ (fun a => evaluate W f ((chartAt (Fin d → ℂ) x).symm a))
      ((chartAt (Fin d → ℂ) x) x) = 0) :
    X.left.presheaf.germ W x.underlying hxW f ∈ maximalIdeal (X.left.presheaf.stalk x.underlying) ^ 2 := by
  classical
  let χ := chartAt (Fin d → ℂ) x
  let D := ComplexPoint.localEtaleCoordinates X d x
  let WP : X.left.Opens := D.ambientCoordinateOpen
  let σ : Fin d → Γ(X.left, WP) := fun k => D.ambientCoordinateSection k
  have hxχ : x ∈ χ.source := mem_chart_source (Fin d → ℂ) x
  have hWP : ∀ p ∈ χ.source, p.underlying ∈ WP := by
    intro p hp
    have h := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source X d x p hp
    have hWeq : WP = D.neighborhood := Scheme.Opens.ι_image_top _
    rw [hWeq]
    exact h
  have hxP : x.underlying ∈ WP := hWP x hxχ
  have hχσ : ∀ p ∈ χ.source, ∀ k, χ p k = evaluate WP (σ k) p := fun p hp k =>
    ComplexPoint.localChart_apply_component_eq_evaluate X d x p hp k
  let cval : Fin d → ℂ := fun k => χ x k
  let s : Fin d → Γ(X.left, WP) := fun k => σ k - a3b4a_gysin_sectionConst X.hom WP (cval k)
  have hs_eval : ∀ p ∈ χ.source, ∀ k, evaluate WP (s k) p = χ p k - cval k := by
    intro p hp k
    rw [a3b4g_evaluate_sub, a3b4a_gysin_evaluate_sectionConst X.hom WP p (hWP p hp), hχσ p hp k]
  have hs0 : ∀ k, evaluate WP (s k) x = 0 := fun k => by rw [hs_eval x hxχ k, sub_self]
  have hsev : ∀ k, (fun a => evaluate WP (s k) (χ.symm a)) =ᶠ[𝓝 (χ x)] (fun a => a k - cval k) := by
    intro k
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hxχ)] with a ha
    rw [hs_eval _ (χ.map_target ha) k, χ.right_inv ha]
  have hunit : IsUnit (fderiv ℂ (fun a k => evaluate WP (s k) (χ.symm a)) (χ x)) := by
    have heq : (fun a k => evaluate WP (s k) (χ.symm a)) =ᶠ[𝓝 (χ x)] (fun a => a - cval) := by
      filter_upwards [Filter.eventually_all.mpr hsev] with a ha
      funext k
      exact ha k
    rw [heq.fderiv_eq, fderiv_sub_const, fderiv_fun_id]
    exact isUnit_one
  have hspan := a3b4g_span_germ_eq_maximalIdeal_of_isUnit_fderiv X x x hxχ WP hxP s hs0 hunit
  have hfm : X.left.presheaf.germ W x.underlying hxW f ∈
      maximalIdeal (X.left.presheaf.stalk x.underlying) :=
    a3b4g_mem_of_stalkHom_eq_zero x _ (by rw [a3b4g_stalkHom_germ W f x hxW, hf0])
  rw [← hspan, Ideal.mem_span_range_iff_exists_fun] at hfm
  obtain ⟨b, hb⟩ := hfm
  choose Wb hxWb β hβ using fun k => X.left.presheaf.exists_germ_eq (b k)
  let W₀ : X.left.Opens := W ⊓ WP ⊓ ⨅ k, Wb k
  have hxW₀ : x.underlying ∈ W₀ :=
    ⟨⟨hxW, hxP⟩, by
      rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
      exact hxWb⟩
  have hW₀P : W₀ ≤ WP := fun _ h => h.1.2
  have hW₀b : ∀ k, W₀ ≤ Wb k := fun k => inf_le_right.trans (iInf_le _ k)
  let β₀ : Fin d → Γ(X.left, W₀) := fun k => X.left.presheaf.map (homOfLE (hW₀b k)).op (β k)
  let s₀ : Fin d → Γ(X.left, W₀) := fun k => X.left.presheaf.map (homOfLE hW₀P).op (s k)
  let F : Γ(X.left, W₀) := ∑ k, β₀ k * s₀ k
  have hβ₀ : ∀ k, X.left.presheaf.germ W₀ x.underlying hxW₀ (β₀ k) = b k := fun k => by
    rw [TopCat.Presheaf.germ_res_apply, hβ k]
  have hs₀ : ∀ k, X.left.presheaf.germ W₀ x.underlying hxW₀ (s₀ k) =
      X.left.presheaf.germ WP x.underlying hxP (s k) := fun k => TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hgermF : X.left.presheaf.germ W x.underlying hxW f =
      X.left.presheaf.germ W₀ x.underlying hxW₀ F := by
    rw [← hb, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hβ₀, hs₀]
  have hev := a3b4g_evaluate_eventuallyEq_of_germ_eq X x x hxχ f F hxW hxW₀ hgermF
  have hnear : ∀ᶠ a in 𝓝 (χ x), χ.symm a ∈ overOpen (X := X) W₀ ∧ a ∈ χ.target := by
    have hcont : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hxχ)
    have hmem : χ.symm (χ x) ∈ overOpen (X := X) W₀ := by rw [χ.left_inv hxχ]; exact hxW₀
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_overOpen W₀).mem_nhds hmem),
      χ.open_target.mem_nhds (χ.map_source hxχ)] with a ha hat
    exact ⟨ha, hat⟩
  let Bf : Fin d → (Fin d → ℂ) → ℂ := fun k a => evaluate W₀ (β₀ k) (χ.symm a)
  have hBan : ∀ k, AnalyticAt ℂ (Bf k) (χ x) := fun k =>
    ComplexPoint.analyticAt_localChart_symm_evaluate X d x (χ.map_source hxχ) W₀ (β₀ k) (by
      change χ.symm (χ x) ∈ _
      rw [χ.left_inv hxχ]
      exact hxW₀)
  have hFeq : (fun a => evaluate W f (χ.symm a)) =ᶠ[𝓝 (χ x)]
      (fun a => ∑ k, Bf k a * (a k - cval k)) := by
    filter_upwards [hev, hnear] with a ha hna
    rw [ha, a3b4g_evaluate_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [a3b4g_evaluate_mul]
    congr 1
    rw [← Point.evaluate_res (X := X) hW₀P (s k) _ hna.1, hs_eval _ (χ.map_target hna.2) k,
      χ.right_inv hna.2]
  have hderiv : HasFDerivAt (fun a => ∑ k, Bf k a * (a k - cval k))
      (∑ k, (Bf k (χ x) • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ) +
        (χ x k - cval k) • fderiv ℂ (Bf k) (χ x))) (χ x) := by
    apply HasFDerivAt.fun_sum
    intro k _
    have h1 := (hBan k).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun a : Fin d → ℂ => a k - cval k)
        (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ) (χ x) :=
      (hasFDerivAt_apply k (χ x)).sub_const _
    exact h1.mul h2
  have hL := (hderiv.congr_of_eventuallyEq hFeq).fderiv
  rw [hd] at hL
  have hBk : ∀ k, Bf k (χ x) = 0 := by
    intro k
    have h1 := congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L (Pi.single k 1)) hL
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.proj_apply, cval, sub_self, zero_smul, add_zero, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    exact h1.symm
  have hbm : ∀ k, b k ∈ maximalIdeal (X.left.presheaf.stalk x.underlying) := by
    intro k
    apply a3b4g_mem_of_stalkHom_eq_zero x
    rw [← hβ₀ k, a3b4g_stalkHom_germ W₀ (β₀ k) x hxW₀]
    have := hBk k
    simp only [Bf, χ.left_inv hxχ] at this
    exact this
  have hsm : ∀ k, X.left.presheaf.germ WP x.underlying hxP (s k) ∈
      maximalIdeal (X.left.presheaf.stalk x.underlying) := fun k =>
    a3b4g_mem_of_stalkHom_eq_zero x _ (by rw [a3b4g_stalkHom_germ WP (s k) x hxP, hs0 k])
  rw [← hb, pow_two]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hbm k) (hsm k)

end HodgeLean.Adapters
