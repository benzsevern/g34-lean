module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientMap
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

/-! # Actual constant coefficient maps under sheafification
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The canonical single-complex sheafification comparison preserves actual coefficient maps. -/
theorem constantAdditivePresheafComplexMap_sheafification {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    (additiveSheafificationComplexFunctor Y).map (constantAdditivePresheafComplexMap φ Y) ≫
        (HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0).hom.app
          (TopCat.Presheaf.const Y (AddCommGrpCat.of S)) =
      (HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0).hom.app
          (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) ≫
        (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat.{0} Y)).map
          ((additiveSheafificationFunctor Y).map (constantAdditivePresheafMap φ Y)) :=
  (HomologicalComplex.singleMapHomologicalComplex (additiveSheafificationFunctor Y) (.up ℕ) 0).hom.naturality
    (constantAdditivePresheafMap φ Y)

end HodgeLean.Foundations.Motives
