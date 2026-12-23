module

public import HodgeLean.Foundations.LefschetzOneOne.Sequence
public import HodgeLean.Foundations.Uniformization
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4CoefficientProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4TorusProofs
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-! # Integral Chern vanishing for the graph-fibre argument -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology CategoryTheory
open HodgeLean.Foundations HodgeLean.Foundations.IntegralHomology
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4ChernProofs

/-- The real torus uniformization gives projective integral first homology, so a
rationally zero Chern class vanishes integrally. -/
theorem integralChernClass_zero_of_rationalChernClass_zero (X : Over (Spec ↧ℂ)) (d : ℕ)
    [GrpObj X] [SmoothOfRelativeDimension d X.hom]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (a : analyticPicard X) (h : rationalChernClass X a = 0) :
    integralChernClass X a = 0 := by
  let T := TopCat.of (ComplexPoint X)
  let U := TopCat.of (UnitAddTorus (Fin (2 * d)))
  let e : T ≅ U := TopCat.isoOfHomeo (complexPointTorusHomeomorph X d)
  let H := (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let e₁ : H1 T ≃ₗ[ℤ] H1 U := (H.mapIso e).toLinearEquiv
  letI : Module.Free ℤ (H1 U) :=
    G34PaperHmwcB4TorusProofs.firstIntegralHomology_unitAddTorus_free (2 * d)
  letI : Module.Free ℤ (H1 T) := Module.Free.of_equiv e₁.symm
  apply G34PaperHmwcB4CoefficientProofs.integralToRational_injective_of_projective_h1 X
  rw [map_zero]
  exact h

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4ChernProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4ChernProofs.integralChernClass_zero_of_rationalChernClass_zero
