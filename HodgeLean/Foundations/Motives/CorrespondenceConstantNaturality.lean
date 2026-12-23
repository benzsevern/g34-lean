module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamAugmentationInt

@[expose] public section

/-! # Naturality of constant coefficient pullback
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The canonical inverse-image isomorphisms for constant sheaves are natural in coefficients. -/
theorem pullbackConstantsIso_hom_naturality {A B : TopCat.{0}} (q : A ⟶ B)
    {V W : AddCommGrpCat.{0}} (u : V ⟶ W) :
    (TopCat.Sheaf.pullback AddCommGrpCat q).map ((TopCat.Sheaf.constantFunctor B).map u) ≫
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q W).hom =
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso q V).hom ≫
        (TopCat.Sheaf.constantFunctor A).map u := by
  let aB := constantSheafAdj (Opens.grothendieckTopology B) AddCommGrpCat isTerminalTop
  let aA := constantSheafAdj (Opens.grothendieckTopology A) AddCommGrpCat isTerminalTop
  exact ((aB.comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q)).leftAdjointUniq aA).hom.naturality u

set_option backward.isDefEq.respectTransparency false in
/-- Restricting constant sheaves commutes with a map of coefficient groups. -/
theorem constantRestriction_naturality {A B : TopCat.{0}} (q : A ⟶ B)
    {V W : AddCommGrpCat.{0}} (u : V ⟶ W) :
    (TopCat.Sheaf.constantFunctor B).map u ≫ TopCat.Sheaf.constantRestriction q W =
      TopCat.Sheaf.constantRestriction q V ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat q).map ((TopCat.Sheaf.constantFunctor A).map u) := by
  have h := congrArg
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv
      ((TopCat.Sheaf.constantFunctor B).obj V) ((TopCat.Sheaf.constantFunctor A).obj W))
    (pullbackConstantsIso_hom_naturality q u)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso_hom_adjunct,
    HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso_hom_adjunct] at h
  exact h

end HodgeLean.Foundations.Motives
