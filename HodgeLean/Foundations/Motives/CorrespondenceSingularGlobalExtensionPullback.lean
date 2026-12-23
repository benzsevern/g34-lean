module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalExtensionNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceSingularComplexPullback

@[expose] public section

/-! # Regrading the actual global singular-cochain pullback
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original global singular extension isomorphisms commute with the actual integer-indexed pullback. -/
theorem singularGlobalExtension_pullback {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
        (TopCat.of (ComplexPoint Y))).mapHomologicalComplex (.up ℤ)).map
        (singularComplexIntPullback f) ≫
      (globalSectionsSingularCochainComplexIntIsoExtendField ℚ X).hom =
    (globalSectionsSingularCochainComplexIntIsoExtendField ℚ Y).hom ≫
      HomologicalComplex.extendMap
        (HodgeLean.Foundations.Program.singularGlobalSheafPullback
          (TopCat.ofHom (Point.continuousMap f))) ComplexShape.embeddingUpNat := by
  rw [globalSectionsSingularExtension_hom, globalSectionsSingularExtension_hom]
  let q := TopCat.ofHom (Point.continuousMap f)
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of (ComplexPoint Y))
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  exact map_extendMappedComplexHom_normalization P G
    (HodgeLean.Foundations.Program.singularCochainSheafComplexPullback ℚ q)

end HodgeLean.Foundations.Motives
