module

public import HodgeLean.Papers.G34.TypeIIIWeilAlgebraicProofs

public section

/-! # Algebraic Weil classes on a type III sixfold

Theorem B of G34 applied to the action of the field `ℚ(√-3)` inside the
quaternion algebra. The statement is an implication from `G34TheoremBStatement A`
for the same variety. It covers the two-dimensional Weil space of the chosen
quadratic field in degree six. Its translates by quaternion units, and Hodge
classes on powers, are outside the statement.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native

namespace HodgeLean.Papers.G34TypeIII

variable {A : Over (Spec ↧ℂ)} [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] {pol : HQ A 2}

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- C3: Theorem B makes the Weil classes of the type III Weil action algebraic. The
Weil type, Rosati and dimension inputs of Theorem B come from `typeIII_lemma81`, and
positivity is the field `Q.positive`. No discriminant condition enters.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, proof, TeX line 637. -/
theorem typeIII_weil_algebraic (hB : G34TheoremBStatement A)
    (Q : TypeIIISixfoldData A pol) :
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
      (typeIIIWeilAction Q) (typeIII_lemma81 Q).2.2.1 :=
  typeIII_weil_algebraic_aux hB Q

/-- The same conclusion for any witness that the action has Weil type. -/
example (hB : G34TheoremBStatement A) (Q : TypeIIISixfoldData A pol)
    (hW : (typeIIIWeilAction Q).IsWeilType) :
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
      (typeIIIWeilAction Q) hW := typeIII_weil_algebraic hB Q

#print axioms typeIII_weil_algebraic

end HodgeLean.Papers.G34TypeIII
