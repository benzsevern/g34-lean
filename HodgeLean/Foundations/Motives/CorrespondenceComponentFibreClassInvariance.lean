module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineComponentFibreRealization
public import HodgeLean.Foundations.Motives.CorrespondenceAffineSectionHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceFamilyHomotopy

@[expose] public section

/-! # Invariance of actual component fibre classes along the complex line
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The literal zero and one fibres of a complex-dominant component have
the same actual rational sheaf cycle class in their component codimension. -/
theorem component_fibre_class_invariance
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (p : ℕ) (hp : Order.coheight y = (p : ℕ∞)) (hX : IsNoetherian X.left) :
    ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 0) hX) =
      ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 1) hX) := by
  obtain ⟨β, hβ⟩ := affine_component_supported_class_exists X y p (by rw [hp])
  rw [affine_component_fibre_realization X y hy p hp hX 0 (Or.inl rfl) β hβ,
    affine_component_fibre_realization X y hy p hp hX 1 (Or.inr rfl) β hβ]
  obtain ⟨H⟩ := affineProductSection_homotopy X 0 1
  let H' : TopCat.Homotopy
      (TopCat.ofHom (Point.continuousMap (affineProductSection X 0)))
      (TopCat.ofHom (Point.continuousMap (affineProductSection X 1))) := H
  have he : cohomologyMap ℚ (2 * p)
      (TopCat.ofHom (Point.continuousMap (affineProductSection X 0))) =
      cohomologyMap ℚ (2 * p)
        (TopCat.ofHom (Point.continuousMap (affineProductSection X 1))) := by
    unfold cohomologyMap
    rw [(HomologicalComplex.linearDualHomotopy
      (H'.singularChainComplexFunctorObjMap (ModuleCat.of ℚ ℚ))).homologyMap_eq (2 * p)]
  rw [he]

#print axioms component_fibre_class_invariance
end HodgeLean.Foundations.Motives
