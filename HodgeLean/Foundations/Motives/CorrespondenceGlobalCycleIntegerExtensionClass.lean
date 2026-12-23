module

public import HodgeLean.Foundations.Motives.CorrespondenceGlobalCycleIntegerExtension
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyMapCycleClass

@[expose] public section

/-! # Classes of actual integer-extended global cocycles
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual extension and global-sections homology comparisons send a natural cocycle class to its integer-extended class. -/
theorem globalCycleIntegerExtension_class (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
      (.up ℕ)).obj I).cycles n) :
    HomologicalComplex.homologyMap
      (HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y) I
          ComplexShape.embeddingUpNat).inv (n : ℤ)
      (((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
        (.up ℕ)).obj I).extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl).inv
        (((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
          (.up ℕ)).obj I).homologyπ n) z)) =
    (TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)).homologyπ
      (n : ℤ) (globalCycleIntegerExtension Y I n z) := by
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
  let C := (G.mapHomologicalComplex (.up ℕ)).obj I
  let e := HomologicalComplex.mapExtendCanonicalIso G I ComplexShape.embeddingUpNat
  let w := (C.extendCyclesIso ComplexShape.embeddingUpNat (j := n) rfl).inv z
  have h := ConcreteCategory.congr_hom
    (C.homologyπ_extendHomologyIso_inv ComplexShape.embeddingUpNat (j := n) rfl) z
  exact (congrArg (HomologicalComplex.homologyMap e.inv (n : ℤ)) h).trans
    (additiveComplex_homologyMap_homologyπ e.inv (n : ℤ) w)

end HodgeLean.Foundations.Motives
