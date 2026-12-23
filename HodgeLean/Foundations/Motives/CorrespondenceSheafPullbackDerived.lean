module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCohomologyNormalization

@[expose] public section

/-! # The derived morphism of constant-sheaf inverse image
-/
noncomputable section
open CategoryTheory TopologicalSpace
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
local instance sheafPullbackSiteDerived (X : TopCat.{0})
    [h : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat X)] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) := h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Constant-sheaf pullback is the exact-functor map between the canonical source and coefficient comparisons. -/
theorem sheafPullback_hom {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf AddCommGrpCat X)]
    [HasDerivedCategory (TopCat.Sheaf AddCommGrpCat Y)]
    (f : X ⟶ Y) (n : ℕ) (a : Sheaf.H (constants Y) n) :
    (sheafPullback f n a).hom =
      (DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat X) 0).map
          (pullbackConstantsIso f (AddCommGrpCat.of (ULift ℤ))).inv ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat f).mapDerivedCategorySingleFunctor 0).inv.app
          ((TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of (ULift ℤ))) ≫
        a.hom.map (TopCat.Sheaf.pullback AddCommGrpCat f).mapDerivedCategory ≫
        (((TopCat.Sheaf.pullback AddCommGrpCat f).mapDerivedCategorySingleFunctor 0).hom.app
          (constants Y))⟦(n : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat X) 0).map
          (pullbackConstantsIso f (AddCommGrpCat.of ℚ)).hom)⟦(n : ℤ)⟧' := by
  change (((Abelian.Ext.mk₀ (pullbackConstantsIso f (AddCommGrpCat.of (ULift ℤ))).inv).comp
    (a.mapExactFunctor (TopCat.Sheaf.pullback AddCommGrpCat f)) (zero_add n)).comp
      (Abelian.Ext.mk₀ (pullbackConstantsIso f (AddCommGrpCat.of ℚ)).hom) (add_zero n)).hom = _
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mapExactFunctor_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]

end HodgeLean.Foundations.Motives
