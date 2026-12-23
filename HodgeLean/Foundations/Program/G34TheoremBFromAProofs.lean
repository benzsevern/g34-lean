module

public import HodgeLean.Foundations.Program.G34TheoremBFromADefs
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! Auxiliary statement for the Theorem A to Theorem B implication. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem g34f_theoremB_of_theoremA_aux (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B) :
    G34TheoremBStatement A := by
  apply g34c_theoremB_of A hTheoremA
  intro W hW pol hη hRos hPos hDim hThmA
  let Q : g32t_Sixfold := { X := A, W := W, pol := pol }
  have hQ : g32t_PolarizedWeil Q := ⟨hDim, hW, hη, hRos, hPos⟩
  exact cqa_weilClassesAlgebraic Q hQ hThmA
    (fun Y _ _ _ _ _ hY WY hWY =>
      cp_surface_weilClassesAlgebraic Y hY (by norm_num) WY hWY)

end HodgeLean.Foundations.Program
