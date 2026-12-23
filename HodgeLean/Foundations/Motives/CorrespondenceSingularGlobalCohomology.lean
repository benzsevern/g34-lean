module

public import HodgeLean.Foundations.Program.SingularGlobalPullback

@[expose] public section

/-! # The actual global singular-cochain comparison on ordinary cohomology
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual ordinary-cochain/sheafification map, with the canonical forgetful homology comparison. -/
def singularGlobalCohomologyMap (X : TopCat.{0}) (n : ℕ) :
    Cohomology ℚ X n →+ (globalSingularCochainSheafComplex ℚ X).homology n :=
  (HomologicalComplex.homologyMap (HodgeLean.Foundations.Program.singularGlobalComparison X) n).hom.comp
    (((SingularCochainComplex ℚ X).sc n).mapHomologyIso
      (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv.hom

end HodgeLean.Foundations.Motives
