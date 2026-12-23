module

public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.F1575Products
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.RationalKernel
public import HodgeLean.Foundations.Program.PrymContractionProjectionInterfaces
public import HodgeLean.Foundations.Symplectic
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

theorem g32c_cupExterior_wedge (Y : Over (Spec ↧ℂ)) [GrpObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (i j k : ℕ) (h : i + j = k) :
    letI := (torusCohomology_cupProductOf Y).finite
    ∀ (v : ⋀[ℂ]^i (ℂ ⊗[ℚ] HQ Y 1)) (w : ⋀[ℂ]^j (ℂ ⊗[ℚ] HQ Y 1)),
      ((cupProductOf Y).cupWedgeMap k).baseChange ℂ
        ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv k).symm
          ⟨(v : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ Y 1)) *
              (w : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ Y 1)), h ▸ SetLike.mul_mem_graded v.property w.property⟩) =
      (cupProductOf Y).cupC h
        (((cupProductOf Y).cupWedgeMap i).baseChange ℂ
          ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv i).symm v))
        (((cupProductOf Y).cupWedgeMap j).baseChange ℂ
          ((HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv j).symm w)) := by
  subst k
  intro v w
  have hw : exteriorPower.wedge ℂ (ℂ ⊗[ℚ] HQ Y 1) i j v w =
      ⟨(v : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ Y 1)) *
        (w : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ Y 1)),
        SetLike.mul_mem_graded v.property w.property⟩ :=
    Subtype.ext (Symplectic.coe_wedge v w)
  simpa only [f1575ExteriorCohomology_eq_baseChange, hw] using
    f1575ExteriorCohomology_wedge (torusCohomology_cupProductOf Y) i j v w


variable {A : g32t_Sixfold}

end HodgeLean.Foundations.Program
