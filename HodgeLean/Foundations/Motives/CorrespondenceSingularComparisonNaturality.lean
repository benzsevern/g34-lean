module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComparisonEdge
public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalRegradeNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceGlobalEdgeNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceGlobalSectionsAdjunct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularInverseImage

@[expose] public section

/-! # Naturality of the original singular-to-hypercohomology comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original rational singular-to-hypercohomology comparison commutes with the actual singular inverse image. -/
theorem singularToSheafHypercohomology_inverseImage {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    (n : ℕ) (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) (n : ℤ)
        (HodgeLean.Adapters.singularToSheafHypercohomology Y ℚ n v) =
      HodgeLean.Adapters.singularToSheafHypercohomology X ℚ n
        (AlgebraicTopology.Singular.cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)) v) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  let rX := fun w => HomologicalComplex.homologyMap
    (globalSectionsSingularCochainComplexIntIsoExtendField ℚ X).inv (n : ℤ)
    (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X))).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl).inv w)
  let rY := fun w => HomologicalComplex.homologyMap
    (globalSectionsSingularCochainComplexIntIsoExtendField ℚ Y).inv (n : ℤ)
    (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ (TopCat.of (ComplexPoint Y))).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl).inv w)
  let b := rY (singularGlobalCohomologyMap (TopCat.of (ComplexPoint Y)) n v)
  let U := globalInverseImageComplexUnit q (singularCochainSheafComplexInt Y ℚ) ≫
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of (ComplexPoint X))).mapHomologicalComplex (.up ℤ)).map (singularComplexInverseImagePullback f)
  let V := ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
    (TopCat.of (ComplexPoint Y))).mapHomologicalComplex (.up ℤ)).map (singularComplexIntPullback f)
  have hUV : U = V :=
    globalSections_sheafComplexPullbackAdjunct q (singularComplexIntPullback f)
  have hr := (congrArg rX (singularGlobalCohomologyMap_naturality q n v)).trans
    (singularGlobalRegrade_inverse_naturality f n
      (singularGlobalCohomologyMap (TopCat.of (ComplexPoint Y)) n v))
  have he := globalSectionsToHypercohomology_inverseImage f (singularComplexInverseImagePullback f) (n : ℤ) b
  have hUVclass := congrArg (fun u :
      TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint Y)) (singularCochainSheafComplexInt Y ℚ) ⟶
        TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) (singularCochainSheafComplexInt X ℚ) =>
      HomologicalComplex.homologyMap u (n : ℤ) b) hUV
  have h1 := congrArg (hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) (n : ℤ))
    (singularToSheafHypercohomology_eq_edge Y n v)
  have h2 := congrArg (globalSectionsToHypercohomology X (singularCochainSheafComplexInt X ℚ) (n : ℤ)) hUVclass
  have h3 := congrArg (globalSectionsToHypercohomology X (singularCochainSheafComplexInt X ℚ) (n : ℤ)) hr.symm
  have h4 := (singularToSheafHypercohomology_eq_edge X n
    (AlgebraicTopology.Singular.cohomologyMap ℚ n q v)).symm
  exact h1.trans (he.symm.trans (h2.trans (h3.trans h4)))

end HodgeLean.Foundations.Motives
