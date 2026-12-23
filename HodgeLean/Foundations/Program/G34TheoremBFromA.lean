module

public import HodgeLean.Foundations.Program.G34TheoremBFromAProofs

@[expose] public section

/-! Implication from global G34 Theorem A to Theorem B through geometric compensation.
Global Theorem A remains an explicit input. -/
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

/-- Theorem B for every polarized Weil sixfold, from global Theorem A.
Source: G34 v1.5 (21 October 2026), Theorem B and Proposition 10.2;
cqa_weilClassesAlgebraic; cp_surface_weilClassesAlgebraic. -/
theorem g34f_theoremB_of_theoremA (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B) :
    G34TheoremBStatement A :=
  g34f_theoremB_of_theoremA_aux A hTheoremA

example := @g34f_theoremB_of_theoremA

/-- Chain check to the actual-cycle field used by the G34 paper statements. -/
example (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (hTheoremA : ∀ (B : Over (Spec ↧ℂ)),
      [GrpObj B] → [IsCommMonObj B] → [IsIntegral B.left] →
      [Smooth B.hom] → [IsProjective B.hom] → G34TheoremAStatement B)
    (W : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hW : letI := (finiteBetti_abelian A).finite 1; W.IsWeilType)
    (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : letI := (finiteBetti_abelian A).finite 1;
      IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) W.J)
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6) :
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) W hW :=
  g34f_theoremB_of_theoremA A hTheoremA W hW pol hη hRos hPos hDim

end HodgeLean.Foundations.Program
