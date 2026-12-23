module

public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.Program.SchoenTransferJ12ProjectiveBooleanModel
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.Program.SchoenTransferJ12BooleanTriangulation

@[expose] public section

/-! # Finite triangulation of the actual projective complex-point space
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.RationalHomologyManifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A projective complex variety has a finite geometric triangulation of its
actual complex-point space.
Source: Bochnak, Coste and Roy, Real Algebraic Geometry (1998), §§2.1–2.2;
Coste, An Introduction to Semialgebraic Geometry (2002), Theorem 4.4. -/
theorem projective_complex_finite_triangulation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Nonempty (FiniteTriangulation (TopCat.of (ComplexPoint X))) := by
  obtain ⟨N, f, ⟨h⟩⟩ := Program.s4_selected_projective_boolean_model X
  exact Program.s4_selected_boolean_finite_triangulation
    (TopCat.of (ComplexPoint X)) N f h

#print axioms projective_complex_finite_triangulation
end HodgeLean.Foundations.Motives
