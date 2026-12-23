module

public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.PWTheorem42Eisenstein
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.Basic
public import HodgeLean.Foundations.ComplexSheafSingular
public import HodgeLean.RealDefs.AbelianVariety
public import HodgeLean.RealDefs.F1569
public import HodgeLean.RealDefs.Operations
public import HodgeLean.RealDefs.WeilClasses

@[expose] public section



/-! # G32 main-theorem skeleton: definitions

Theorem A is recorded as an unasserted statement using the existing membership and Weil-class
vocabulary. Its proof needs the family, period-map dominance and spreading constructions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A] [IsIntegral A.left]
  [Smooth A.hom] [IsProjective A.hom]

/-- **G32 Theorem A, as a statement.** Membership includes dimension six, Weil type,
positive polarization and Hermitian discriminant class `[-2]`. Its proof needs the family,
period-map dominance and spreading constructions.
Source: G32 v0.16, Theorem A and Theorem 7.2. -/
def G32TheoremAStatement
    (W : letI := (torusCohomology_cupProductOf A).finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finiteBetti_abelian A)
          (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
          (torusCohomology_cupProductOf A)).weight1 3)
    (pol : HQ A 2) : Prop :=
  ∀ (hM : IsMemberOfM (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) W pol),
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) W hM.isWeilType

end HodgeLean.Papers
