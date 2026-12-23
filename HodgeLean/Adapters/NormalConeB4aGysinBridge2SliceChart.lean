module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2SliceTangent
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PrescribedChart
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2AmbientFibre

@[expose] public section

/-! # Reformulated bridge of A3-B4a: the ambient chart with the slice coordinates

In the setting of S2b, the sections `g₀, …, g_r` are the first coordinates of a holomorphic chart
of `Z(ℂ)` into `ℂʳ⁺¹ × ℂᶜ`, centred at the point of `K` over `y` and with source inside `U`. In the
chart of a smooth affine open of `Z` of dimension `r + c + 1`, the derivative of `g_r = t − s` is
nonzero and vanishes along the fibre, while along the support of the special fibre the derivative
of `g₀, …, g_{r−1}` is invertible; so the derivative of `g` is surjective.
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §1.1.5 and §2.2; Hartshorne, *Algebraic
Geometry*, Proposition III.10.4. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Point Topology Filter

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient chart with the slice coordinates. -/
theorem a3b4g_slice_chart_exists
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (c : ℕ) (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hwy : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
        (a3b2_point ℂ s)) rfl y)
    (hgℓ : ∀ z ∈ Point.overOpen (X := Over.mk q) U,
      Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hgen : a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔
      a3b4g_familyRadical q i U g 0 wC.underlying hw =
        IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying)) :
    ∃ Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)),
      a3b4_IsHolChart q Φ ∧ a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source ∧
      Φ (a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC) = 0 ∧
      Φ.source ⊆ Point.overOpen (X := Over.mk q) U ∧
      (∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z)) := by
  classical
  haveI : IsClosedImmersion i := hi
  haveI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  haveI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  obtain ⟨hdimy, -, hG'⟩ := a3b4g_slice_tangent h hq i hi hK hiK c s r e hS he y hy hyS U g wC hw
    hwy hgℓ hg0 hgen
  let pZ := pullback.fst h (a3b2_point ℂ s)
  let qs := pZ ≫ q
  let Xs := Over.mk qs
  let XZ := Over.mk q
  let jZ : Xs ⟶ XZ := Over.homMk pZ rfl
  letI : LocallyOfFiniteType XZ.hom := ‹LocallyOfFiniteType q›
  letI : QuasiCompact XZ.hom := ‹QuasiCompact q›
  letI : IsSeparated XZ.hom := ‹IsSeparated q›
  letI : Smooth XZ.hom := ‹Smooth q›
  letI : Smooth Xs.hom := ‹Smooth qs›
  letI : LocallyOfFiniteType Xs.hom := inferInstanceAs (LocallyOfFiniteType qs)
  letI : QuasiCompact Xs.hom := inferInstanceAs (QuasiCompact qs)
  letI : IsSeparated Xs.hom := inferInstanceAs (IsSeparated qs)
  set x := Point.map jZ y with hxdef
  have hxwC : Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ) wC = x := hwy
  -- an affine open of `Z` of fixed dimension
  obtain ⟨Z₁, hZ₁, hxZ₁, M, hM⟩ := a3b4g_exists_affine_smoothOfRelativeDimension XZ x.underlying
  haveI := hM
  have hdimx : ringKrullDim (Z.presheaf.stalk x.underlying) = M :=
    a3b4g_ringKrullDim_stalk_of_openScheme XZ Z₁ (m := M) x hxZ₁
  have hcod := (a3b4g_fibre_codim_one h hq s y.underlying).1
  have hMrc : M = (r + 1) + c := by
    change ringKrullDim (Z.presheaf.stalk (pZ y.underlying)) = M at hdimx
    rw [hdimy, hdimx] at hcod
    have : ((r + c + 1 : ℕ) : WithBot ℕ∞) = (M : WithBot ℕ∞) := by exact_mod_cast hcod
    have := (WithBot.coe_inj.mp this)
    have := ENat.coe_inj.mp this
    omega
  subst hMrc
  let Y₁ := ComplexPoint.openScheme XZ Z₁
  let ι₁ := ComplexPoint.openInclusion XZ Z₁
  letI : IsAffine Y₁.left := hZ₁
  letI : LocallyOfFiniteType Y₁.hom := inferInstanceAs (LocallyOfFiniteType (Z₁.ι ≫ XZ.hom))
  letI : QuasiCompact Y₁.hom := (quasiCompact_iff_compactSpace Y₁.hom).2 inferInstance
  letI : IsSeparated Y₁.hom := inferInstanceAs (IsSeparated (Z₁.ι ≫ XZ.hom))
  let x₁ := ComplexPoint.asOpenPoint XZ Z₁ x hxZ₁
  have hx₁ : Point.map ι₁ x₁ = x :=
    Over.OverMorphism.ext (ComplexPoint.liftToOpen_fac XZ Z₁ x hxZ₁)
  let χ := chartAt (Fin ((r + 1) + c) → ℂ) x₁
  have hxχ : x₁ ∈ χ.source := mem_chart_source _ x₁
  set a₀ := χ x₁ with ha₀
  have hxU : x ∈ Point.overOpen (X := XZ) U := by
    rw [← hxwC]
    exact hw
  let Γf : (Fin ((r + 1) + c) → ℂ) → (Fin (r + 1) → ℂ) := fun a j =>
    Point.evaluate (X := XZ) U (g j) (Point.map ι₁ (χ.symm a))
  have hΓcomp_an : ∀ j, AnalyticAt ℂ (fun a => Γf a j) a₀ := by
    intro j
    have h := ComplexPoint.analyticAt_localChart_symm_evaluate Y₁ ((r + 1) + c) x₁
      (χ.map_source hxχ) (ι₁.left ⁻¹ᵁ U) (ι₁.left.app U (g j)) (by
        change χ.symm a₀ ∈ _
        rw [ha₀, χ.left_inv hxχ]
        change (Point.map ι₁ x₁).underlying ∈ U
        rw [hx₁]
        exact hxU)
    convert h using 1
    funext a
    exact Point.evaluate_map ι₁ U (g j) _
  have hΓan : AnalyticAt ℂ Γf a₀ := analyticAt_pi_iff.mpr hΓcomp_an
  have hDΓ : ∀ j, (ContinuousLinearMap.proj j).comp (fderiv ℂ Γf a₀) =
      fderiv ℂ (fun a => Γf a j) a₀ := fun j =>
    ((hasFDerivAt_pi'.mp hΓan.differentiableAt.hasFDerivAt) j).fderiv.symm
  -- the derivative of the family parameter
  have hcontχ : ContinuousAt (fun a => Point.map ι₁ (χ.symm a)) a₀ :=
    (Point.continuous_map ι₁).continuousAt.comp (χ.continuousAt_symm (χ.map_source hxχ))
  have hnear1 : ∀ᶠ a in 𝓝 a₀, Point.map ι₁ (χ.symm a) ∈ Point.overOpen (X := XZ) U :=
    hcontχ.preimage_mem_nhds ((isOpen_overOpen (X := XZ) U).mem_nhds (by
      change Point.map ι₁ (χ.symm (χ x₁)) ∈ _
      rw [χ.left_inv hxχ, hx₁]
      exact hxU))
  have hlast_eq : (fun a => Γf a (Fin.last r)) =ᶠ[𝓝 a₀] (fun a => Point.evaluate (X := XZ) ⊤
      (h.appLE ⊤ ⊤ le_top (a3b4g_lineParameter s)) (Point.map ι₁ (χ.symm a))) := by
    filter_upwards [hnear1] with a ha
    change Point.evaluate (X := XZ) U (g (Fin.last r)) _ = _
    rw [hgℓ _ ha, a3b4g_evaluate_lineSection h hq s ⊤ _ trivial]
  have hlast_ne : fderiv ℂ (fun a => Γf a (Fin.last r)) a₀ ≠ 0 := by
    rw [hlast_eq.fderiv_eq]
    exact a3b4g_lineParameter_fderiv_ne_zero h hq s Z₁ (M := (r + 1) + c) x₁ y hx₁
  -- the chart coordinates as regular functions on `Z`
  let D := ComplexPoint.localEtaleCoordinates Y₁ ((r + 1) + c) x₁
  let WP : Y₁.left.Opens := D.ambientCoordinateOpen
  let σc : Fin ((r + 1) + c) → Γ(Y₁.left, WP) := fun l => D.ambientCoordinateSection l
  have hWPχ : ∀ p ∈ χ.source, p.underlying ∈ WP := by
    intro p hp
    have hh := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source Y₁ _ x₁ p hp
    have hWeq : WP = D.neighborhood := Scheme.Opens.ι_image_top _
    rw [hWeq]
    exact hh
  have hχσ : ∀ p ∈ χ.source, ∀ l, χ p l = evaluate WP (σc l) p := fun p hp l =>
    ComplexPoint.localChart_apply_component_eq_evaluate Y₁ _ x₁ p hp l
  let σZ : Fin ((r + 1) + c) → Γ(Z, Z₁.ι ''ᵁ WP) := fun l => (Z₁.ι.appIso WP).inv (σc l)
  have hσZ : ∀ p : ComplexPoint Y₁, ∀ l, Point.evaluate (X := XZ) (Z₁.ι ''ᵁ WP) (σZ l)
      (Point.map ι₁ p) = evaluate WP (σc l) p := fun p l =>
    ComplexPoint.evaluate_openEquiv XZ Z₁ (σc l) p
  -- the support curve
  have hey : e y = ((e y).1, 0) := Prod.ext rfl ((hS y hy).mp hyS)
  set v₀ := e y with hv₀
  set u₀ := (e y).1 with hu₀
  let inl0 : (Fin r → ℂ) → (Fin r → ℂ) × (Fin c → ℂ) := fun u => (u, 0)
  have hu₀v : inl0 u₀ = v₀ := hey.symm
  have hv₀t : v₀ ∈ e.target := e.map_source hy
  have hinlan : ∀ u, AnalyticAt ℂ inl0 u := fun u =>
    (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)).analyticAt u
  let γ : (Fin r → ℂ) → ComplexPoint XZ := fun u => Point.map jZ (e.symm (inl0 u))
  have hγ0 : γ u₀ = x := by
    change Point.map jZ (e.symm (inl0 u₀)) = x
    rw [hu₀v, hv₀, e.left_inv hy]
  have hγc : ContinuousAt γ u₀ :=
    (Point.continuous_map jZ).continuousAt.comp
      ((e.continuousAt_symm (by rw [hu₀v]; exact hv₀t)).comp (hinlan u₀).continuousAt)
  have hγU : ∀ᶠ u in 𝓝 u₀, γ u ∈ Point.overOpen (X := XZ) U :=
    hγc.preimage_mem_nhds ((isOpen_overOpen (X := XZ) U).mem_nhds (by rw [hγ0]; exact hxU))
  have hγr : ∀ᶠ u in 𝓝 u₀, Point.evaluate (X := XZ) U (g (Fin.last r)) (γ u) = 0 := by
    filter_upwards [hγU] with u hu
    rw [hgℓ _ hu]
    exact sub_eq_zero.mpr (a3b4a_lineCoord_fibre h hq s _)
  let cfun : (Fin r → ℂ) → (Fin ((r + 1) + c) → ℂ) := fun u l =>
    Point.evaluate (X := XZ) (Z₁.ι ''ᵁ WP) (σZ l) (γ u)
  have hxWP : x ∈ Point.overOpen (X := XZ) (Z₁.ι ''ᵁ WP) := by
    rw [← hx₁]
    exact ⟨x₁.underlying, hWPχ x₁ hxχ, rfl⟩
  have hcan : AnalyticAt ℂ cfun u₀ := by
    rw [analyticAt_pi_iff]
    intro l
    have h1 := a3b4g_evaluate_comp_chart_analytic Xs XZ jZ e he (Z₁.ι ''ᵁ WP) (σZ l) v₀ hv₀t (by
      change Point.map jZ (e.symm v₀) ∈ _
      rw [hv₀, e.left_inv hy]
      exact hxWP)
    rw [← hu₀v] at h1
    exact h1.comp (hinlan u₀)
  have hc0 : cfun u₀ = a₀ := by
    funext l
    change Point.evaluate (X := XZ) (Z₁.ι ''ᵁ WP) (σZ l) (γ u₀) = χ x₁ l
    rw [hγ0, ← hx₁, hσZ, hχσ x₁ hxχ]
  have hO : IsOpen (Point.map ι₁ '' χ.source) :=
    (ComplexPoint.isOpenEmbedding_map_open XZ Z₁).isOpenMap _ χ.open_source
  have hγO : ∀ᶠ u in 𝓝 u₀, γ u ∈ Point.map ι₁ '' χ.source :=
    hγc.preimage_mem_nhds (hO.mem_nhds (by rw [hγ0, ← hx₁]; exact ⟨x₁, hxχ, rfl⟩))
  have hcrel : ∀ᶠ u in 𝓝 u₀, Point.map ι₁ (χ.symm (cfun u)) = γ u := by
    filter_upwards [hγO] with u hu
    obtain ⟨p, hp, hpu⟩ := hu
    have hcp : cfun u = χ p := by
      funext l
      change Point.evaluate (X := XZ) (Z₁.ι ''ᵁ WP) (σZ l) (γ u) = χ p l
      rw [← hpu, hσZ, hχσ p hp]
    rw [hcp, χ.left_inv hp, hpu]
  -- derivatives along the curve
  set dc := fderiv ℂ cfun u₀ with hdc
  have hcd : HasFDerivAt cfun dc u₀ := hcan.differentiableAt.hasFDerivAt
  have hcomp : ∀ j, HasFDerivAt (fun u => Point.evaluate (X := XZ) U (g j) (γ u))
      ((fderiv ℂ (fun a => Γf a j) a₀).comp dc) u₀ := by
    intro j
    have h1 : HasFDerivAt (fun a => Γf a j) (fderiv ℂ (fun a => Γf a j) a₀) (cfun u₀) := by
      rw [hc0]
      exact (hΓcomp_an j).differentiableAt.hasFDerivAt
    refine (h1.comp u₀ hcd).congr_of_eventuallyEq ?_
    filter_upwards [hcrel] with u hu
    change Point.evaluate (X := XZ) U (g j) (γ u) =
      Point.evaluate (X := XZ) U (g j) (Point.map ι₁ (χ.symm (cfun u)))
    rw [hu]
  have hlast0 : (fderiv ℂ (fun a => Γf a (Fin.last r)) a₀).comp dc = 0 := by
    have h1 := hcomp (Fin.last r)
    have h2 : HasFDerivAt (fun u => Point.evaluate (X := XZ) U (g (Fin.last r)) (γ u))
        (0 : (Fin r → ℂ) →L[ℂ] ℂ) u₀ :=
      (hasFDerivAt_const (0 : ℂ) u₀).congr_of_eventuallyEq hγr
    exact h1.unique h2
  let G' : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) := ContinuousLinearMap.pi fun k =>
    (fderiv ℂ (fun a => Γf a k.castSucc) a₀).comp dc
  have hG'eq : fderiv ℂ (fun u (k : Fin r) => Point.evaluate (X := XZ) U (g k.castSucc)
      (Point.map jZ (e.symm (u, 0)))) u₀ = G' :=
    (hasFDerivAt_pi'.mpr fun k => hcomp k.castSucc).fderiv
  have hG'inj : Function.Injective G' := by
    rw [← hG'eq]
    exact hG'
  have hG'surj : Function.Surjective G' :=
    LinearMap.injective_iff_surjective.mp hG'inj
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, fderiv ℂ (fun a => Γf a (Fin.last r)) a₀ w₁ = 1 := by
    by_contra hcon
    push_neg at hcon
    apply hlast_ne
    ext w
    by_contra hw
    have := hcon ((fderiv ℂ (fun a => Γf a (Fin.last r)) a₀ w)⁻¹ • w)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw] at this
    exact this rfl
  have hsurj : Function.Surjective (fderiv ℂ Γf a₀) := by
    intro β
    obtain ⟨ξ, hξ⟩ := hG'surj (fun k => β k.castSucc -
      β (Fin.last r) * fderiv ℂ (fun a => Γf a k.castSucc) a₀ w₁)
    refine ⟨β (Fin.last r) • w₁ + dc ξ, ?_⟩
    funext j
    have hj := congrArg (fun L : (Fin ((r + 1) + c) → ℂ) →L[ℂ] ℂ => L (β (Fin.last r) • w₁ + dc ξ))
      (hDΓ j)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.proj_apply] at hj
    rw [hj, map_add, map_smul, smul_eq_mul]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have := congrArg (fun L : (Fin r → ℂ) →L[ℂ] ℂ => L ξ) hlast0
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.zero_apply] at this
      rw [this, hw₁, mul_one, add_zero]
    · have := congrFun hξ k
      simp only [G', ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp',
        Function.comp_apply] at this
      rw [this]
      ring
  obtain ⟨Φ, hΦ, hxΦ, hΦ0, hΦU, hΦg⟩ := a3b4g_prescribed_chart (q := q) Z₁ (n := r + 1) (c := c)
    x₁ U g (by rw [hx₁]; exact hxU) (fun j => by rw [hx₁, ← hxwC]; exact hg0 j) hsurj
  refine ⟨Φ, hΦ, ?_, ?_, hΦU, hΦg⟩
  · change Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ) wC ∈ Φ.source
    rw [hxwC, ← hx₁]
    exact hxΦ
  · change Φ (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ) wC) = 0
    rw [hxwC, ← hx₁]
    exact hΦ0

end HodgeLean.Adapters
