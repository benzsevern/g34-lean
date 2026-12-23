module

public import HodgeLean.Foundations.Motives.CorrespondenceFieldCohomologyPullback

@[expose] public section

/-! # Rational Hodge classes under actual constant-sheaf inverse image
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Exact inverse image on the actual constant rational complexes preserves rational Hodge classes. -/
theorem constantInverseImage_hodgeClasses {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (p : ℕ) (a : H^(2 * p)(Y; ℚ)) (ha : a ∈ Hdg^p(Y; ℚ)) :
    hypercohomologyAddEquivConstantCohomology ℚ X (2 * p)
        (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) (2 * p)
          ((hypercohomologyAddEquivConstantCohomology ℚ Y (2 * p)).symm a)) ∈ Hdg^p(X; ℚ) := by
  let b := hypercohomologyAddEquivConstantCohomology ℚ X (2 * p)
    (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) (2 * p)
      ((hypercohomologyAddEquivConstantCohomology ℚ Y (2 * p)).symm a))
  change fieldToDeRhamCohomology ℚ Y (2 * p) a ∈ hodgePiece Y p p (2 * p : ℕ) at ha
  change fieldToDeRhamCohomology ℚ X (2 * p) b ∈ hodgePiece X p p (2 * p : ℕ)
  have hFX := deRhamInverseImagePullback_mem_hodgeFiltration f (p : ℤ) (2 * p : ℕ)
    (fieldToDeRhamCohomology ℚ Y (2 * p) a) ha.1
  have hbF : fieldToDeRhamCohomology ℚ X (2 * p) b ∈ F^p H_dR^(2 * p : ℕ)(X) :=
    (fieldToDeRhamCohomology_inverseImage ℚ f (2 * p) a) ▸ hFX
  refine ⟨hbF, ?_⟩
  change deRhamConj X (2 * p : ℕ) (fieldToDeRhamCohomology ℚ X (2 * p) b) ∈
    F^p H_dR^(2 * p : ℕ)(X)
  rw [HodgeLean.RealDefs.deRhamConj_fieldToDeRhamCohomology X (2 * p) b]
  exact hbF

end HodgeLean.Foundations.Motives
