module

public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.AbelianHomPullbackDegrees
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.RationalKernel
public import HodgeLean.Foundations.ExteriorBaseChangeNaturality
public import HodgeLean.Foundations.Program.PrymContractionTwoDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.Operations

@[expose] public section




noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option Elab.async false
open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

theorem g32c_cupC_pullback {Y B : Over (Spec ↧ℂ)}
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [GrpObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (f : B ⟶ Y) (n : ℕ) :
    letI := (torusCohomology_cupProductOf Y).finite
    letI := (torusCohomology_cupProductOf B).finite
    ∀ w : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ Y 1),
      (homPullback f n).baseChange ℂ
        (((cupProductOf Y).cupWedgeMap n).baseChange ℂ
          ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm w)) =
      ((cupProductOf B).cupWedgeMap n).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm
          (exteriorPower.map n ((homPullback f 1).baseChange ℂ) w)) := by
  intro w
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    spec_homPullback_cupWedgeMap, LinearMap.baseChange_comp, LinearMap.comp_apply,
    g32c_exterior_baseChange_symm_natural]

variable {A : g32t_Sixfold}

end HodgeLean.Foundations.Program
