module

public import HodgeLean.Papers.SkeletonG34Defs
public import HodgeLean.Foundations.Program.G32Native.TypeIIISixfold

public section

/-! # Body for algebraicity of the Weil classes of a type III sixfold -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native

namespace HodgeLean.Papers.G34TypeIII

variable {A : Over (Spec ↧ℂ)} [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] {pol : HQ A 2}

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

theorem typeIII_weil_algebraic_aux (hB : G34TheoremBStatement A)
    (Q : TypeIIISixfoldData A pol) :
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
      (typeIIIWeilAction Q) (typeIII_lemma81 Q).2.2.1 := by
  obtain ⟨-, hdim, hW, hR, -⟩ := typeIII_lemma81 Q
  exact hB (typeIIIWeilAction Q) hW pol Q.nondegenerate hR Q.positive hdim

end HodgeLean.Papers.G34TypeIII
