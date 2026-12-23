module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveRelativeCapSupport
public import HodgeLean.Foundations.Motives.CorrespondenceRationalCycleHomology
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse
public import HodgeLean.Foundations.Motives.CorrespondenceGraphGrading
public import HodgeLean.Foundations.Motives.CorrespondenceFundamentalCycleModels
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ImageDensity

@[expose] public section

/-! # Actual source support of the capped graph class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual capped graph prime has a homology lift on the original smooth
source of the graph, with the original degree and normalization retained.
Source: Hatcher, Algebraic Topology, §3.3; Fulton, Intersection Theory, §19.1. -/
theorem graphCappedClass_supported (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) :
    ∃ y : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * nX),
      homologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap (a2_graph f))) y =
        rationalCycleHomologyClass (gagam_product X Y) (nY + nX) nY nX
          (by simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY)
          rfl (a2_graphCorr f) := by
  classical
  let P := gagam_product X Y
  let G := a2_graph f
  let z := G.left (genericPoint X.left)
  have hz : Order.coheight z = nY := graph_point_coheight X Y nX nY hX hY f
  have hP : TopologicalSpace.dim P.left = nY + nX := by
    simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY
  obtain ⟨β, hβ, hd⟩ := normalized_prime_deRham_representative P nY z hz
  have hb := normalized_prime_absolute_field_comparison P nY z hz β hβ
  clear hβ hd
  have hs : a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
      Set.range (Point.map G) := by
    rw [← imageCycle_integral_eq_single G.left (inferInstance : IsNoetherian P.left)]
    exact a3b5_imageCycle_support_eq_range G
  generalize hS : a3b4_cycleSupport P.hom
    (Function.locallyFinsuppWithin.single z (1 : ℚ)) = S at β hb
  have hS' : S = Set.range (Point.map G) := hS.symm.trans hs
  clear hS
  subst S
  have he : cupComparison P (2 * nY) (cycleComponentSheafClass P z hz) =
      relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint P)) (Set.range (Point.map G))ᶜ)
        (2 * nY) β := by
    let (U : TopologicalSpace.Opens (ComplexPoint P)) : ParacompactSpace U :=
      openParacompactSpace P U
    apply (spec_singularToFieldCohomology_bijective ℚ P (2 * nY)).injective
    rw [singularToFieldCohomology_cupComparison]
    exact hb.symm
  let w : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * nY + 2 * nX) :=
    (eqToIso (congrArg (fun m => Homology ℚ (TopCat.of (ComplexPoint P)) m)
      (show 2 * nY + 2 * nX = 2 * (nY + nX) by omega).symm)).hom
        (canonicalTopCycle P (nY + nX) hP)
  obtain ⟨y, hy⟩ := closedImmersion_relative_cap_support P G (2 * nY) (2 * nX) β w
  refine ⟨y, ?_⟩
  change homologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap G)) y =
    rationalCycleHomologyClass P (nY + nX) nY nX hP rfl
      (Function.locallyFinsuppWithin.single z (1 : ℚ))
  rw [rationalCycleHomologyClass_single P (nY + nX) nY nX hP rfl z hz]
  change homologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap G)) y =
    singularCohomologyCap ℚ (TopCat.of (ComplexPoint P)) (2 * nY) (2 * nX)
      (cupComparison P (2 * nY) (cycleComponentSheafClass P z hz)) w
  rw [he]
  exact hy

end HodgeLean.Foundations.Motives
