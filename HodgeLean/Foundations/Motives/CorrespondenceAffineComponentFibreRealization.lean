module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyClasses
public import HodgeLean.Foundations.Motives.CorrespondenceFamilyRealization
public import HodgeLean.Foundations.Motives.CorrespondenceComponentBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceImageCycleIsoInverse
public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductSection
public import HodgeLean.Foundations.Motives.CorrespondenceHomPullbackSingularField

@[expose] public section

/-! # Actual fibre realization as pullback along the canonical affine section
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The normalized ambient class realizes the original component fibre
on the original variety by pullback along its canonical section. -/
theorem affine_component_fibre_realization
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (p : ℕ) (hp : Order.coheight y = (p : ℕ∞)) (hX : IsNoetherian X.left)
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let h := affineComplexFamilyParameter (a3n_p X)
    let q := h ≫ a3b2_lineToBase ℂ
    let i := affineFamilyImmersion (cycleComponentι (a3n_T X).left y) (a3n_p X)
    let G := affine_product_family_geometry X
    let γ := a3b3_imageCycle i G.2.2.1
    letI : Smooth q := G.2.2.2.1
    letI : QuasiCompact q := G.2.2.2.2.1
    letI : IsSeparated q := G.2.2.2.2.2
    ∀ β : RelativeCohomology ℚ
        (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * p),
      a3b4_IsCycleClass q γ p β →
      ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y c) hX) =
        singularToFieldCohomology ℚ X (2 * p)
          (cohomologyMap ℚ (2 * p)
            (TopCat.ofHom (Point.continuousMap (affineProductSection X c)))
            (relativeCohomologyToAbsolute ℚ
              (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * p) β)) := by
  intro h q i G γ
  letI : Smooth q := G.2.2.2.1
  letI : QuasiCompact q := G.2.2.2.2.1
  letI : IsSeparated q := G.2.2.2.2.2
  intro β hβ
  letI : IsNoetherian (pullback (a3n_p X) (a3m_Pnκ 1 0) : Scheme.{0}) := G.2.2.1
  letI : Smooth h := G.1
  letI : Smooth q := G.2.2.2.1
  letI : QuasiCompact q := G.2.2.2.2.1
  letI : IsSeparated q := G.2.2.2.2.2
  let i₀ := cycleComponentι (a3n_T X).left y
  let hK := affineComplexFamilyParameter (i₀ ≫ a3n_p X)
  have hi : IsClosedImmersion i := affineFamilyImmersion_closed i₀ (a3n_p X)
  letI := hi
  have hiK : i ≫ h = hK := affineFamilyImmersion_parameter i₀ (a3n_p X)
  letI : Flat (i₀ ≫ a3n_p X) := complex_dominant_component_flat X y hy
  have hflat : Flat hK := affineComplexFamilyParameter_flat _
  have hcodim : ∀ ξ ∈ γ.support, (p : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    rw [← hp]
    exact affine_component_imageCycle_codim_bound X y G.2.2.1 ξ hξ
  let S := affineProductFibre X c
  have GS := affine_product_fibre_geometry X c
  letI : IsIntegral S.left := GS.1
  letI : Smooth S.hom := GS.2.1
  letI : IsProjective S.hom := GS.2.2
  letI : IsIntegral (pullback h (a3b2_point ℂ c) : Scheme.{0}) := by
    change IsIntegral S.left
    infer_instance
  letI : IsProjective (pullback.fst h (a3b2_point ℂ c) ≫ q) := by
    change IsProjective S.hom
    infer_instance
  let r := affineProductFibreProjection X c
  letI : IsIso r := affineProductFibreProjection_isIso X c
  let g := a3b4a_fibreMap i h hK hiK c
  letI : IsClosedImmersion g := a3b4a_gysin_fibreMap_isClosedImmersion i h hK hiK c
  let hS := a3b4a_fibre_isNoetherian h c
  have hcs : ∀ ξ ∈ (a3b3_imageCycle g hS).support, (p : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    rw [← hp]
    exact affine_component_fibre_imageCycle_codim_bound X y hy c hS ξ hξ
  have hf := family_normalized_class_ordinary_realization (q := q) h rfl i hi hK hiK
    hflat p hcodim β hβ c hcs
  have hcycle : a3b3_imageCycle (g ≫ r.left) hX =
      a3b3_imageCycle (componentFibreToBase X y c) hX :=
    affine_component_family_fibre_imageCycle X y c hX
  have hpure : ∀ x, a3b3_imageCycle (g ≫ r.left) hX x ≠ 0 →
      Order.coheight x = (p : ℕ∞) := by
    intro x hx
    rw [hcycle] at hx
    have hy' : a3n_h X y = genericPoint (g3c_P 1) := by
      change a3n_π (a3n_p X y) = _
      rw [hy, a3k_π_generic]
    exact (component_endpoint_fibre_imageCycle_pure X y hy' c hc hX x hx).trans hp
  have ht := imageCycle_realization_iso_inverse r g hS hX p hpure
  rw [hcycle] at ht
  rw [← ht, ← hf, homPullback_singularToFieldCohomology]
  have he : TopCat.ofHom (Point.continuousMap (affineProductSection X c)) =
      TopCat.ofHom (Point.continuousMap (inv r)) ≫
        a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ c)) rfl := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change Point.map (inv r ≫ affineProductFibreInclusion X c) x =
      Point.map (affineProductFibreInclusion X c) (Point.map (inv r) x)
    exact Point.map_comp_apply _ _ _
  rw [he, cohomologyMap_comp, LinearMap.comp_apply]

#print axioms affine_component_fibre_realization
end HodgeLean.Foundations.Motives
