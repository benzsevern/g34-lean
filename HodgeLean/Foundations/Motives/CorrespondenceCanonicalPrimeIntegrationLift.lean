module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalProjectionSupportedTrace
public import HodgeLean.Foundations.Motives.CorrespondenceGysinCycleClassDegreeTransport
public import HodgeLean.Foundations.Motives.CorrespondencePrimeIntegrationGraphFactor
public import HodgeLean.Foundations.Motives.CorrespondencePrimeSupportMap
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse

@[expose] public section

/-! # Prime integration with the specified normalized graph and canonical lift
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A normalized original graph-prime representative yields the specified
canonical relative lift of original prime integration in every target
codimension. Its local evaluations remain the actual relative cross evaluations. -/
theorem prime_integration_canonical_graph_lift
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hnX : 0 < nX)
    (hd : p + nY = q + nX) (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p) :
    let P := gagam_product X Y
    let γ : AlgebraicCycle P.left ℚ :=
      Function.locallyFinsuppWithin.single ((a2_graph f).left z) 1
    let SΓ := a3b4_cycleSupport P.hom γ
    let T := (complexPointProdHomeomorph X Y) '' SΓ
    let S := a3b4_cycleSupport Y.hom
      (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ))
    ∃ δ : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint P)) SΓᶜ) (2 * (nX + q)),
      a3b4_IsCycleClass P.hom γ (nX + q) δ ∧
      ∃ hTS : ∀ a ∈ T, a.2 ∈ S,
      relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint Y)) Sᶜ) (2 * q)
        (canonicalSupportedProductTraceDegree X nX hX hnX
          (TopCat.of (ComplexPoint Y)) T S hTS (2 * q) (2 * (nX + q))
          (by omega)
          (relativeCohomologyMap ℚ (2 * (nX + q))
            (productSupportComparisonPair X Y SΓ) δ)) =
        cupComparison Y (2 * q)
          (gysin f nX nY p q hq hd (cycleComponentSheafClass X z hz)) := by
  dsimp only
  let P := gagam_product X Y
  let G := a2_graph f
  let s : P ⟶ Y := CartesianMonoidalCategory.snd X Y
  let w := G.left z
  let γ : AlgebraicCycle P.left ℚ := Function.locallyFinsuppWithin.single w 1
  let SΓ := a3b4_cycleSupport P.hom γ
  let T := (complexPointProdHomeomorph X Y) '' SΓ
  let S := a3b4_cycleSupport Y.hom
    (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ))
  have hw : Order.coheight w = nX + q := by
    have hw' : Order.coheight w = ((p + nY : ℕ) : ℕ∞) := by
      simpa only [w, G, hz, Nat.cast_add] using graph_coheight_apply X Y nX nY hX hY f z
    rw [show p + nY = nX + q by omega] at hw'
    simpa only [Nat.cast_add] using hw'
  obtain ⟨δ, hδ, _⟩ := normalized_prime_deRham_representative P (nX + q) w hw
  refine ⟨δ, hδ, ?_⟩
  have hgs : G ≫ s = f := CartesianMonoidalCategory.lift_snd _ _
  have hpoint : s.left w = f.left z := congrArg (fun t : X ⟶ Y => t.left z) hgs
  have hsource : ∀ a ∈ SΓ, Point.map s a ∈ S := by
    simpa only [SΓ, γ, S, hpoint] using prime_cycle_support_maps_into_image P Y s w
  have hTS : ∀ a ∈ T, a.2 ∈ S := by
    rintro _ ⟨a, ha, rfl⟩
    exact hsource a ha
  refine ⟨hTS, ?_⟩
  let c := ccm3_cycleClass P (nX + q) γ
  have hc : c = cycleComponentSheafClass P w hw :=
    (cycleClass_single P (nX + q) w hw 1).trans (one_smul _ _)
  have hδabs : relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint P)) SΓᶜ)
      (2 * (nX + q)) δ = cupComparison P (2 * (nX + q)) c := by
    rw [hc]
    let (U : Opens (ComplexPoint P)) : ParacompactSpace U := openParacompactSpace P U
    apply (spec_singularToFieldCohomology_bijective ℚ P (2 * (nX + q))).injective
    rw [singularToFieldCohomology_cupComparison]
    exact normalized_prime_absolute_field_comparison P (nX + q) w hw δ hδ
  let β := relativeCohomologyMap ℚ (2 * (nX + q))
    (productSupportComparisonPair X Y SΓ) δ
  have hβabs := productSupportComparisonPair_absolute X Y SΓ (2 * (nX + q)) δ c hδabs
  have hcanon := canonicalSupportedProductTraceDegree_projection_integration X Y
    nX nY q hX hY hnX hq T S hTS β
  rw [hβabs, LinearEquiv.symm_apply_apply] at hcanon
  have hfactor := prime_integration_factors_through_graph X Y nX nY p q hX hY hp hq hd f z hz
  have hindex := gysin_cycleClass_degree_congr s (nX + nY) nY
    (nX + q) (p + nY) q (by omega) hq (by omega) (by omega) γ
  exact hcanon.trans (congrArg (cupComparison Y (2 * q)) (hindex.trans hfactor.symm))

end HodgeLean.Foundations.Motives
