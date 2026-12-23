module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyQuasiIsoLinearEquiv
public import HodgeConjecture.Mathlib.CategoryTheory.ZeroMorphismsCompat
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

/-! # The actual constant-presheaf and constant-sheaf complex identification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The canonical single-complex sheafification isomorphism extended to integer degrees. -/
def constantPresheafSheafComplexIsoInt (X : Over (Spec ↧ℂ)) (R : Type) [Field R] :
    (((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))).extend
        ComplexShape.embeddingUpNat) ≅ constantFieldSheafComplexInt R X :=
  (ComplexShape.embeddingUpNat.extendFunctor (AnalyticAdditiveSheaf X)).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (presheafToSheaf (Opens.grothendieckTopology
        (TopCat.of (ComplexPoint X))) AddCommGrpCat) (.up ℕ) 0).app
        (TopCat.Presheaf.const (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R)))

end HodgeLean.Foundations.Motives
