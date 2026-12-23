module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PointCoordinates
public import HodgeLean.Adapters.NormalConeB4aClassAnalyticInverseDimensions
public import HodgeLean.Adapters.NormalConeB4aGysinSmoothParametrization

@[expose] public section

/-! # Reformulated bridge of A3-B4a: coordinates of a fibre chart

For a closed immersion `i : K ⟶ Z` and a smooth scheme `P` of relative dimension `n` immersed in
`K`, the coordinates of the chart of `P(ℂ)` at a complex point lift to regular functions on an
affine open of `Z`; along the inverse chart they are the coordinates. For a smooth complex scheme
`X` with a holomorphic chart `e` into `ℂʳ × ℂᶜ` and an open of `X` of relative dimension `m`, the
chart of the open at a point of `e.source` differs from `e` by an analytic map with injective
derivative, and `m = r + c`. Source: Serre, *Géométrie algébrique et géométrie analytique*, §2;
Grauert–Remmert, *Coherent Analytic Sheaves*, §1.1.5. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Point Topology Filter

/-- Lifted chart coordinates. -/
theorem a3b4g_lifted_chart_coordinates
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (i : K ⟶ Z) [IsClosedImmersion i] {Q : K ⟶ Spec (CommRingCat.of ℂ)} (hQ : i ≫ q = Q)
    (P : Over (Spec (CommRingCat.of ℂ))) {n : ℕ}
    [SmoothOfRelativeDimension n P.hom] [LocallyOfFiniteType P.hom]
    (ψ : P ⟶ Over.mk Q) [IsImmersion ψ.left] (x : ComplexPoint P) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U) (_ : i.base (Point.map ψ x).underlying ∈ U)
      (F : Fin n → Γ(Z, U)),
      (∀ k, Point.evaluate (X := Over.mk q) U (F k)
        (Point.map (ψ ≫ (Over.homMk i hQ : Over.mk Q ⟶ Over.mk q)) x) = 0) ∧
      (fun b k => Point.evaluate (X := Over.mk q) U (F k)
        (Point.map (ψ ≫ (Over.homMk i hQ : Over.mk Q ⟶ Over.mk q))
          ((chartAt (Fin n → ℂ) x).symm b))) =ᶠ[𝓝 (chartAt (Fin n → ℂ) x x)]
        (fun b => b - chartAt (Fin n → ℂ) x x) := by
  classical
  let φ : Over.mk Q ⟶ Over.mk q := Over.homMk i hQ
  let f : P ⟶ Over.mk q := ψ ≫ φ
  set w := Point.map ψ x with hw_def
  let χ := chartAt (Fin n → ℂ) x
  let D := ComplexPoint.localEtaleCoordinates P n x
  let WP : P.left.Opens := D.ambientCoordinateOpen
  let σ : Fin n → Γ(P.left, WP) := fun k => D.ambientCoordinateSection k
  have hxχ : x ∈ χ.source := mem_chart_source (Fin n → ℂ) x
  have hWP : ∀ p ∈ χ.source, p.underlying ∈ WP := by
    intro p hp
    have h := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source P n x p hp
    have hWeq : WP = D.neighborhood := Scheme.Opens.ι_image_top _
    rw [hWeq]
    exact h
  have hxW : x.underlying ∈ WP := hWP x hxχ
  have hχσ : ∀ p ∈ χ.source, ∀ k, χ p k = evaluate WP (σ k) p := fun p hp k =>
    ComplexPoint.localChart_apply_component_eq_evaluate P n x p hp k
  let γ : Fin n → P.left.presheaf.stalk x.underlying := fun k =>
    P.left.presheaf.germ WP x.underlying hxW (σ k)
  choose τ hτ using fun k => ψ.left.stalkMap_surjective x.underlying (γ k)
  obtain ⟨U, hU, hwU, gt, hgt⟩ := a3b4g_closed_immersion_affine_germ_lifts_core i w.underlying n τ
  let cval : Fin n → ℂ := fun k => χ x k
  let g : Fin n → Γ(Z, U) := fun k => gt k - a3b4a_gysin_sectionConst q U (cval k)
  have hxV : x.underlying ∈ f.left ⁻¹ᵁ U := hwU
  have hgermf : ∀ k, P.left.presheaf.germ (f.left ⁻¹ᵁ U) x.underlying hxV (f.left.app U (gt k)) =
      γ k := by
    intro k
    rw [← hτ k, ← hgt k, Scheme.Hom.germ_stalkMap_apply]
    exact (Scheme.Hom.germ_stalkMap_apply ψ.left (i ⁻¹ᵁ U) x.underlying hwU _).symm
  have hev : ∀ k, (fun b => evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) (χ.symm b)) =ᶠ[𝓝 (χ x)]
      (fun b => b k) := by
    intro k
    have h1 := a3b4g_evaluate_eventuallyEq_of_germ_eq P x x hxχ (f.left.app U (gt k)) (σ k)
      hxV hxW (hgermf k)
    filter_upwards [h1, χ.open_target.mem_nhds (χ.map_source hxχ)] with b hb hbt
    rw [hb, ← hχσ _ (χ.map_target hbt) k, χ.right_inv hbt]
  have hval : ∀ k, evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) x = cval k := by
    intro k
    have h := (hev k).eq_of_nhds
    simp only [χ.left_inv hxχ] at h
    exact h
  have hnear : ∀ᶠ b in 𝓝 (χ x), (χ.symm b).underlying ∈ f.left ⁻¹ᵁ U := by
    have hcont : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hxχ)
    have hmem : χ.symm (χ x) ∈ overOpen (X := P) (f.left ⁻¹ᵁ U) := by
      rw [χ.left_inv hxχ]; exact hxV
    exact hcont.preimage_mem_nhds ((isOpen_overOpen _).mem_nhds hmem)
  have hgev : ∀ p : ComplexPoint P, p.underlying ∈ f.left ⁻¹ᵁ U → ∀ k,
      evaluate (X := Over.mk q) U (g k) (Point.map f p) =
        evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) p - cval k := by
    intro p hp k
    have hpU : (Point.map f p).underlying ∈ U := hp
    rw [a3b4g_evaluate_sub, a3b4a_gysin_evaluate_sectionConst q U _ hpU, Point.evaluate_map]
  refine ⟨U, hU, hwU, g, fun k => ?_, ?_⟩
  · change evaluate (X := Over.mk q) U (g k) (Point.map f x) = 0
    rw [hgev x hxV k, hval k, sub_self]
  · filter_upwards [Filter.eventually_all.mpr hev, hnear] with b hb hbV
    funext k
    change evaluate (X := Over.mk q) U (g k) (Point.map f (χ.symm b)) = b k - χ x k
    rw [hgev _ hbV k, hb k]

set_option backward.isDefEq.respectTransparency false in
/-- The chart of a fixed-dimension open compared with a holomorphic chart. -/
theorem a3b4g_open_chart_transition (X : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (U : X.left.Opens) {m r c : ℕ}
    [SmoothOfRelativeDimension m (ComplexPoint.openScheme X U).hom]
    [LocallyOfFiniteType (ComplexPoint.openScheme X U).hom]
    [QuasiCompact (ComplexPoint.openScheme X U).hom] [IsSeparated (ComplexPoint.openScheme X U).hom]
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart X.hom e) (x : ComplexPoint (ComplexPoint.openScheme X U))
    (hx : Point.map (ComplexPoint.openInclusion X U) x ∈ e.source) :
    m = r + c ∧ ∃ T : ((Fin r → ℂ) × (Fin c → ℂ)) → (Fin m → ℂ),
      T (e (Point.map (ComplexPoint.openInclusion X U) x)) = chartAt (Fin m → ℂ) x x ∧
      AnalyticAt ℂ T (e (Point.map (ComplexPoint.openInclusion X U) x)) ∧
      Function.Injective (fderiv ℂ T (e (Point.map (ComplexPoint.openInclusion X U) x))) ∧
      ∀ᶠ v in 𝓝 (e (Point.map (ComplexPoint.openInclusion X U) x)),
        T v ∈ (chartAt (Fin m → ℂ) x).target ∧
          Point.map (ComplexPoint.openInclusion X U) ((chartAt (Fin m → ℂ) x).symm (T v)) =
            e.symm v := by
  classical
  let P := ComplexPoint.openScheme X U
  let ι := ComplexPoint.openInclusion X U
  let χ := chartAt (Fin m → ℂ) x
  haveI : Nonempty (ComplexPoint P) := ⟨x⟩
  let ψ' : OpenPartialHomeomorph (ComplexPoint P) (ComplexPoint X) :=
    (ComplexPoint.isOpenEmbedding_map_open X U).toOpenPartialHomeomorph _
  let L : ((Fin r → ℂ) × (Fin c → ℂ)) ≃L[ℂ] (Fin (r + c) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let S : OpenPartialHomeomorph (Fin m → ℂ) (Fin (r + c) → ℂ) :=
    χ.symm.trans (ψ'.trans (e.trans L.toHomeomorph.toOpenPartialHomeomorph))
  have hSapply : ∀ a, S a = L (e (Point.map ι (χ.symm a))) := fun a => rfl
  have hSsource : S.source = χ.target ∩ χ.symm ⁻¹' (Point.map ι ⁻¹' e.source) := by
    simp only [S, ψ', OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.univ_inter,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rfl
  have hxχ : x ∈ χ.source := mem_chart_source (Fin m → ℂ) x
  have hχx : χ x ∈ S.source := by
    rw [hSsource]
    refine ⟨χ.map_source hxχ, ?_⟩
    change Point.map ι (χ.symm (χ x)) ∈ e.source
    rw [χ.left_inv hxχ]
    exact hx
  have hS : AnalyticOnNhd ℂ S S.source := by
    intro a ha
    rw [hSsource] at ha
    have h := a3b4a_gysin_smooth_source_coordinate_parametrization P X m r c ι e he x a ha
    exact (L.toContinuousLinearMap.analyticAt _).comp h
  have hdim : m = r + c := a3b4a_classAnalyticChart_dimensions S hS ⟨_, hχx⟩
  have hSinv := a3b4a_classAnalyticInverse_dimensions S hS
  let v₀ := e (Point.map ι x)
  have hSχ : S (χ x) = L v₀ := by
    rw [hSapply, χ.left_inv hxχ]
  have hLt : L v₀ ∈ S.target := hSχ ▸ S.map_source hχx
  let T : ((Fin r → ℂ) × (Fin c → ℂ)) → (Fin m → ℂ) := fun v => S.symm (L v)
  have hT0 : T v₀ = χ x := by
    change S.symm (L v₀) = χ x
    rw [← hSχ, S.left_inv hχx]
  have hTan : AnalyticAt ℂ T v₀ := (hSinv _ hLt).comp (L.toContinuousLinearMap.analyticAt _)
  have hinj : Function.Injective (fderiv ℂ T v₀) := by
    have hS1 : HasFDerivAt S (fderiv ℂ S (T v₀)) (T v₀) := by
      rw [hT0]
      exact (hS _ hχx).differentiableAt.hasFDerivAt
    have hT1 : HasFDerivAt T (fderiv ℂ T v₀) v₀ := hTan.differentiableAt.hasFDerivAt
    have hcomp := hS1.comp v₀ hT1
    have hid : (fun v => S (T v)) =ᶠ[𝓝 v₀] (fun v => L v) := by
      have hopen : ∀ᶠ v in 𝓝 v₀, L v ∈ S.target :=
        L.continuous.continuousAt.preimage_mem_nhds (S.open_target.mem_nhds hLt)
      filter_upwards [hopen] with v hv
      exact S.right_inv hv
    have huniq := (hcomp.congr_of_eventuallyEq hid.symm).unique L.toContinuousLinearMap.hasFDerivAt
    have key : ∀ u, fderiv ℂ S (T v₀) (fderiv ℂ T v₀ u) = L u := fun u =>
      congrArg (fun φ : (Fin r → ℂ) × (Fin c → ℂ) →L[ℂ] (Fin (r + c) → ℂ) => φ u) huniq
    intro u₁ u₂ h12
    apply L.injective
    rw [← key u₁, ← key u₂, h12]
  refine ⟨hdim, T, hT0, hTan, hinj, ?_⟩
  have hopen : ∀ᶠ v in 𝓝 v₀, L v ∈ S.target :=
    L.continuous.continuousAt.preimage_mem_nhds (S.open_target.mem_nhds hLt)
  filter_upwards [hopen, e.open_target.mem_nhds (e.map_source hx)] with v hv hve
  have hsrc : T v ∈ S.source := S.map_target hv
  rw [hSsource] at hsrc
  refine ⟨hsrc.1, ?_⟩
  have hST : S (T v) = L v := S.right_inv hv
  rw [hSapply] at hST
  have hev : e (Point.map ι (χ.symm (T v))) = v := L.injective hST
  exact (e.left_inv hsrc.2).symm.trans (congrArg e.symm hev)

end HodgeLean.Adapters
