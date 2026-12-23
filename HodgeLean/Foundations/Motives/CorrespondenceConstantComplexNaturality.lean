module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantNaturality

@[expose] public section

/-! # Coefficient naturality for constant complex pullback
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Pullback of nonnegative constant complexes commutes with coefficient morphisms. -/
theorem constantSheafComplexPullbackNat_naturality {A B : TopCat.{0}} (q : A ⟶ B)
    {V W : AddCommGrpCat.{0}} (u : V ⟶ W) :
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).map
        ((TopCat.Sheaf.constantFunctor B).map u) ≫ constantSheafComplexPullbackNat q W =
      constantSheafComplexPullbackNat q V ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).map
            ((TopCat.Sheaf.constantFunctor A).map u)) := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (TopCat.Sheaf.constantFunctor B).map u ≫ TopCat.Sheaf.constantRestriction q W = _
  exact constantRestriction_naturality q u

/-- Pullback of integer-indexed constant complexes commutes with coefficient morphisms. -/
theorem constantSheafComplexPullbackInt_naturality {A B : TopCat.{0}} (q : A ⟶ B)
    {V W : AddCommGrpCat.{0}} (u : V ⟶ W) :
    HomologicalComplex.extendMap
        ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).map
          ((TopCat.Sheaf.constantFunctor B).map u)) ComplexShape.embeddingUpNat ≫
        constantSheafComplexPullbackInt q W =
      constantSheafComplexPullbackInt q V ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendMap
            ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).map
              ((TopCat.Sheaf.constantFunctor A).map u)) ComplexShape.embeddingUpNat) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  exact extendMappedComplexHom_naturality P ComplexShape.embeddingUpNat
    ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat B)).map ((TopCat.Sheaf.constantFunctor B).map u))
    ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat A)).map ((TopCat.Sheaf.constantFunctor A).map u))
    (constantSheafComplexPullbackNat q V) (constantSheafComplexPullbackNat q W)
    (constantSheafComplexPullbackNat_naturality q u)

end HodgeLean.Foundations.Motives
