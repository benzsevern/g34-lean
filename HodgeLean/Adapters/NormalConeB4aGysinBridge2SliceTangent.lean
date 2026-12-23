module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2FibreChart
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2SpanDerivative
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2OpenCharts
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2LineParameter
public import HodgeLean.Adapters.NormalConeB4aGysinSupport
public import HodgeLean.Adapters.NormalConeB4aGysinClass

@[expose] public section

/-! # Reformulated bridge of A3-B4a: tangent data of the slice coordinates

In the setting of S2b: the local ring of the special fibre `Z_s` at `y` has dimension `r + c`;
regular functions on `Z` near the image of `y` whose derivatives, read through the holomorphic
chart `e` of `Z_s(ℂ)`, are jointly injective; and the derivative of the first `r` slice
coordinates along the support `e⁻¹(ℂʳ × 0)` is injective. The last statement combines the
generation hypothesis, which makes every regular function a combination of the coordinates along
the reduced special fibre, with the joint injectivity. Source: Serre, *Géométrie algébrique et
géométrie analytique*, §2; Matsumura, *Commutative Ring Theory*, §14. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Point Topology Filter

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tangent data of the slice coordinates. -/
theorem a3b4g_slice_tangent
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
    ringKrullDim ((pullback h (a3b2_point ℂ s)).presheaf.stalk y.underlying) = (r + c : ℕ) ∧
    (∃ (U' : Z.Opens) (F : Fin (r + c) → Γ(Z, U')),
      Point.map (Over.homMk (pullback.fst h (a3b2_point ℂ s)) rfl :
        Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q) ⟶ Over.mk q) y ∈
          Point.overOpen (X := Over.mk q) U' ∧
      (∀ l, Point.evaluate (X := Over.mk q) U' (F l)
        (Point.map (Over.homMk (pullback.fst h (a3b2_point ℂ s)) rfl :
          Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q) ⟶ Over.mk q) y) = 0) ∧
      ∃ D : ((Fin r → ℂ) × (Fin c → ℂ)) →L[ℂ] (Fin (r + c) → ℂ),
        HasFDerivAt (fun v l => Point.evaluate (X := Over.mk q) U' (F l)
          (Point.map (Over.homMk (pullback.fst h (a3b2_point ℂ s)) rfl :
            Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q) ⟶ Over.mk q) (e.symm v))) D (e y) ∧
        Function.Injective D) ∧
    Function.Injective (fderiv ℂ (fun u (k : Fin r) => Point.evaluate (X := Over.mk q) U (g k.castSucc)
      (Point.map (Over.homMk (pullback.fst h (a3b2_point ℂ s)) rfl :
        Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q) ⟶ Over.mk q) (e.symm (u, 0)))) (e y).1) := by
  classical
  haveI : IsClosedImmersion i := hi
  haveI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  haveI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  let pZ := pullback.fst h (a3b2_point ℂ s)
  let qs := pZ ≫ q
  let Xs := Over.mk qs
  let XZ := Over.mk q
  let jZ : Xs ⟶ XZ := Over.homMk pZ rfl
  letI : LocallyOfFiniteType XZ.hom := ‹LocallyOfFiniteType q›
  letI : QuasiCompact XZ.hom := ‹QuasiCompact q›
  letI : IsSeparated XZ.hom := ‹IsSeparated q›
  letI : Smooth Xs.hom := ‹Smooth qs›
  letI : LocallyOfFiniteType Xs.hom := inferInstanceAs (LocallyOfFiniteType qs)
  letI : QuasiCompact Xs.hom := inferInstanceAs (QuasiCompact qs)
  letI : IsSeparated Xs.hom := inferInstanceAs (IsSeparated qs)
  -- an affine open of the fibre of fixed dimension
  obtain ⟨Ws, hWs, hyWs, m, hm⟩ := a3b4g_exists_affine_smoothOfRelativeDimension Xs y.underlying
  haveI := hm
  let Ps := ComplexPoint.openScheme Xs Ws
  let ιW := ComplexPoint.openInclusion Xs Ws
  letI : IsAffine Ps.left := hWs
  letI : LocallyOfFiniteType Ps.hom := inferInstanceAs (LocallyOfFiniteType (Ws.ι ≫ Xs.hom))
  letI : QuasiCompact Ps.hom := (quasiCompact_iff_compactSpace Ps.hom).2 inferInstance
  letI : IsSeparated Ps.hom := inferInstanceAs (IsSeparated (Ws.ι ≫ Xs.hom))
  let yP := ComplexPoint.asOpenPoint Xs Ws y hyWs
  have hyP : Point.map ιW yP = y := Over.OverMorphism.ext (ComplexPoint.liftToOpen_fac Xs Ws y hyWs)
  obtain ⟨hmrc, T, hT0, hTan, hTinj, hTev⟩ :=
    a3b4g_open_chart_transition Xs Ws (m := m) e he yP (by rw [hyP]; exact hy)
  rw [hyP] at hT0 hTan hTinj hTev
  have hdimy : ringKrullDim ((pullback h (a3b2_point ℂ s)).presheaf.stalk y.underlying) = m :=
    a3b4g_ringKrullDim_stalk_of_openScheme Xs Ws (m := m) y hyWs
  subst hmrc
  haveI : IsImmersion ιW.left := inferInstanceAs (IsImmersion Ws.ι)
  obtain ⟨U', hU', hU'x, Fc, hFc0, hFcev⟩ :=
    a3b4g_lifted_chart_coordinates (q := q) pZ (Q := qs) rfl Ps (n := r + c) ιW yP
  set x := Point.map jZ y with hxdef
  have hmapP : ∀ p, Point.map (ιW ≫ (Over.homMk pZ rfl : Over.mk qs ⟶ Over.mk q)) p =
      Point.map jZ (Point.map ιW p) := fun p => rfl
  have hxU' : x ∈ Point.overOpen (X := XZ) U' := by
    change pZ.base y.underlying ∈ U'
    rw [← hyP]
    exact hU'x
  have hF0 : ∀ l, Point.evaluate (X := XZ) U' (Fc l) x = 0 := by
    intro l
    have := hFc0 l
    rwa [hmapP, hyP] at this
  have hey : e y = ((e y).1, 0) := Prod.ext rfl ((hS y hy).mp hyS)
  set v₀ := e y with hv₀
  set u₀ := (e y).1 with hu₀
  let χ := chartAt (Fin (r + c) → ℂ) yP
  let Hf : ((Fin r → ℂ) × (Fin c → ℂ)) → (Fin (r + c) → ℂ) := fun v l =>
    Point.evaluate (X := XZ) U' (Fc l) (Point.map jZ (e.symm v))
  have hTcont : Tendsto T (𝓝 v₀) (𝓝 (χ yP)) := by
    rw [← hT0]
    exact hTan.continuousAt
  have hHf : Hf =ᶠ[𝓝 v₀] fun v => T v - χ yP := by
    filter_upwards [hTev, hTcont.eventually hFcev] with v hv hv2
    rw [← hv2]
    funext l
    simp only [Hf]
    rw [hmapP, hv.2]
  have hHfD : HasFDerivAt Hf (fderiv ℂ T v₀) v₀ :=
    (hTan.differentiableAt.hasFDerivAt.sub_const _).congr_of_eventuallyEq hHf
  refine ⟨by rw [hdimy], ⟨U', Fc, hxU', hF0, fderiv ℂ T v₀, hHfD, hTinj⟩, ?_⟩
  -- the curve along the support
  let inl0 : (Fin r → ℂ) → (Fin r → ℂ) × (Fin c → ℂ) := fun u => (u, 0)
  have hinl : ∀ u, HasFDerivAt inl0 (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)) u :=
    fun u => (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)).hasFDerivAt
  have hu₀ : inl0 u₀ = v₀ := hey.symm
  let γ : (Fin r → ℂ) → ComplexPoint XZ := fun u => Point.map jZ (e.symm (inl0 u))
  have hv₀t : v₀ ∈ e.target := e.map_source hy
  have hγ0 : γ u₀ = x := by
    change Point.map jZ (e.symm (inl0 u₀)) = x
    rw [hu₀, hv₀, e.left_inv hy]
  have hinlc : ContinuousAt inl0 u₀ := (continuous_id.prodMk continuous_const).continuousAt
  have htarget : ∀ᶠ u in 𝓝 u₀, inl0 u ∈ e.target :=
    hinlc.preimage_mem_nhds (e.open_target.mem_nhds (by rw [hu₀]; exact hv₀t))
  have hγc : ContinuousAt γ u₀ :=
    (Point.continuous_map jZ).continuousAt.comp
      ((e.continuousAt_symm (by rw [hu₀]; exact hv₀t)).comp hinlc)
  have hxwC : Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ) wC = x := hwy
  have hxU : x ∈ Point.overOpen (X := XZ) U := by
    rw [← hxwC]
    exact hw
  have hγK : ∀ᶠ u in 𝓝 u₀,
      γ u ∈ Set.range (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ)) := by
    filter_upwards [htarget] with u hu
    have hsrc := e.map_target hu
    have hz : (e (e.symm (inl0 u))).2 = 0 := by rw [e.right_inv hu]
    have hS' := (hS _ hsrc).mpr hz
    have hKs := (a3b4a_gysin_fibre_support q i h hK hiK s _).mpr hS'
    rw [a3b4a_gysin_imageCycle_support] at hKs
    haveI : IsClosedImmersion (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ).left :=
      inferInstanceAs (IsClosedImmersion i)
    rw [ComplexPoint.range_map_of_closedImmersion]
    exact hKs
  have hγU : ∀ᶠ u in 𝓝 u₀, γ u ∈ Point.overOpen (X := XZ) U :=
    hγc.preimage_mem_nhds ((isOpen_overOpen (X := XZ) U).mem_nhds (by rw [hγ0]; exact hxU))
  have hγr : ∀ᶠ u in 𝓝 u₀, Point.evaluate (X := XZ) U (g (Fin.last r)) (γ u) = 0 := by
    filter_upwards [hγU] with u hu
    rw [hgℓ _ hu]
    exact sub_eq_zero.mpr (a3b4a_lineCoord_fibre h hq s _)
  have hgan : ∀ k : Fin r, AnalyticAt ℂ
      (fun u => Point.evaluate (X := XZ) U (g k.castSucc) (γ u)) u₀ := by
    intro k
    have h1 := a3b4g_evaluate_comp_chart_analytic Xs XZ jZ e he U (g k.castSucc) v₀ hv₀t (by
      change Point.map jZ (e.symm v₀) ∈ _
      rw [hv₀, e.left_inv hy]
      exact hxU)
    rw [← hu₀] at h1
    exact h1.comp (by
      have : AnalyticAt ℂ inl0 u₀ :=
        (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)).analyticAt u₀
      exact this)
  have hg0' : ∀ k : Fin r, Point.evaluate (X := XZ) U (g k.castSucc) (γ u₀) = 0 := by
    intro k
    rw [hγ0, ← hxwC]
    exact hg0 _
  have hxwU' : i.base wC.underlying ∈ U' := by
    have : (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ XZ) wC).underlying ∈ U' := by
      rw [hxwC]
      exact hxU'
    exact this
  have hspan : ∀ l, ∃ α : Fin r → ℂ, HasFDerivAt
      (fun u => Point.evaluate (X := XZ) U' (Fc l) (γ u))
      (∑ k, α k • fderiv ℂ (fun u => Point.evaluate (X := XZ) U (g k.castSucc) (γ u)) u₀) u₀ := by
    intro l
    exact a3b4g_span_derivative_of_generation i U g wC hw hgen γ u₀ (hγ0.trans hxwC.symm) hγc hγK
      hγr (fun k => (hgan k).differentiableAt) hg0' U' (Fc l) hxwU' (by rw [hγ0]; exact hF0 l)
  choose α hα using hspan
  have hchain : ∀ l, HasFDerivAt (fun u => Point.evaluate (X := XZ) U' (Fc l) (γ u))
      ((ContinuousLinearMap.proj l).comp ((fderiv ℂ T v₀).comp
        (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ)))) u₀ := by
    intro l
    have h1 : HasFDerivAt (fun u => Hf (inl0 u))
        ((fderiv ℂ T v₀).comp (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin c → ℂ))) u₀ := by
      have hHfD' : HasFDerivAt Hf (fderiv ℂ T v₀) (inl0 u₀) := by
        rw [hu₀]
        exact hHfD
      exact hHfD'.comp u₀ (hinl u₀)
    exact (hasFDerivAt_pi'.mp h1) l
  let Gf : (Fin r → ℂ) → (Fin r → ℂ) := fun u k =>
    Point.evaluate (X := XZ) U (g k.castSucc) (γ u)
  have hGd : HasFDerivAt Gf (fderiv ℂ Gf u₀) u₀ :=
    (differentiableAt_pi.mpr fun k => (hgan k).differentiableAt).hasFDerivAt
  have hGcomp : ∀ k, fderiv ℂ (fun u => Point.evaluate (X := XZ) U (g k.castSucc) (γ u)) u₀ =
      (ContinuousLinearMap.proj k).comp (fderiv ℂ Gf u₀) := fun k =>
    ((hasFDerivAt_pi'.mp hGd) k).fderiv
  change Function.Injective (fderiv ℂ Gf u₀)
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hD : fderiv ℂ T v₀ (ξ, 0) = 0 := by
    funext l
    have huniq := (hα l).unique (hchain l)
    have := congrArg (fun L : (Fin r → ℂ) →L[ℂ] ℂ => L ξ) huniq
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, hGcomp, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.proj_apply, hξ, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
      ContinuousLinearMap.inl_apply] at this
    exact this.symm
  have hz := hTinj (hD.trans (map_zero _).symm)
  exact congrArg Prod.fst hz

end HodgeLean.Adapters
