module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamAugmentation
public import HodgeLean.Foundations.Motives.CorrespondenceExtendMapNaturality

@[expose] public section

/-! # Pullback on constant coefficient complexes
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Restriction of constants as a map of nonnegative constant sheaf complexes. -/
def constantSheafComplexPullbackNat {A B : TopCat.{0}} (q : A ⟶ B) (V : AddCommGrpCat.{0}) :
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
      ((TopCat.Sheaf.constantFunctor B).obj V) ⟶
    ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
        ((TopCat.Sheaf.constantFunctor A).obj V)) :=
  (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).map
      (TopCat.Sheaf.constantRestriction q V) ≫
    (HomologicalComplex.singleMapHomologicalComplex
      (TopCat.Sheaf.pushforward AddCommGrpCat q) (ComplexShape.up ℕ) 0).inv.app
        ((TopCat.Sheaf.constantFunctor A).obj V)

/-- Restriction on the integer-indexed extensions of the actual constant complexes. -/
def constantSheafComplexPullbackInt {A B : TopCat.{0}} (q : A ⟶ B) (V : AddCommGrpCat.{0}) :
    ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).obj
      ((TopCat.Sheaf.constantFunctor B).obj V)).extend ComplexShape.embeddingUpNat ⟶
    ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).obj
        ((TopCat.Sheaf.constantFunctor A).obj V)).extend ComplexShape.embeddingUpNat) := by
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat q).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact extendMappedComplexHom (TopCat.Sheaf.pushforward AddCommGrpCat q)
    ComplexShape.embeddingUpNat (constantSheafComplexPullbackNat q V)

end HodgeLean.Foundations.Motives
