module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitComparisonForms

@[expose] public section

/-! # Actual module comparisons in open scheme squares

Open restrictions are compared through their literal pullback square of morphisms.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual module comparison for a square with open vertical morphisms. -/
def pullbackOpenSquare {X Y X' Y' : Scheme} (f : X ⟶ Y)
    (s : X' ⟶ X) (t : Y' ⟶ Y) (r : X' ⟶ Y')
    [IsOpenImmersion s] [IsOpenImmersion t] (h : s ≫ f = r ≫ t) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor s ≅
      Scheme.Modules.restrictFunctor t ⋙ Scheme.Modules.pullback r :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
      (Scheme.Modules.restrictFunctorIsoPullback s) ≪≫
    Scheme.Modules.pullbackComp s f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp r t).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback t).symm
      (Scheme.Modules.pullback r)

/-- The actual module comparison in an open square preserves the unit maps. -/
theorem pullbackOpenSquare_unit {X Y X' Y' : Scheme} (f : X ⟶ Y)
    (s : X' ⟶ X) (t : Y' ⟶ Y) (r : X' ⟶ Y')
    [IsOpenImmersion s] [IsOpenImmersion t] (h : s ≫ f = r ≫ t) :
    ((pullbackOpenSquare f s t r h).app (unit Y)).hom ≫
        (Scheme.Modules.pullback r).map (Scheme.Modules.restrictUnitIso t).hom ≫
        (pullbackUnit r).hom =
      (Scheme.Modules.restrictFunctor s).map (pullbackUnit f).hom ≫
        (Scheme.Modules.restrictUnitIso s).hom := by
  have hn := (Scheme.Modules.restrictFunctorIsoPullback s).hom.naturality (pullbackUnit f).hom
  change (Scheme.Modules.restrictFunctor s).map (pullbackUnit f).hom ≫
      ((Scheme.Modules.restrictFunctorIsoPullback s).app (unit X)).hom =
    ((Scheme.Modules.restrictFunctorIsoPullback s).app
      ((Scheme.Modules.pullback f).obj (unit Y))).hom ≫
      (Scheme.Modules.pullback s).map (pullbackUnit f).hom at hn
  calc
    _ = ((Scheme.Modules.restrictFunctorIsoPullback s).app
          ((Scheme.Modules.pullback f).obj (unit Y))).hom ≫
        ((Scheme.Modules.pullbackComp s f).app (unit Y)).hom ≫
        ((Scheme.Modules.pullbackCongr h).app (unit Y)).hom ≫
        ((Scheme.Modules.pullbackComp r t).app (unit Y)).inv ≫
        (Scheme.Modules.pullback r).map
          (((Scheme.Modules.restrictFunctorIsoPullback t).app (unit Y)).inv ≫
            (Scheme.Modules.restrictUnitIso t).hom) ≫ (pullbackUnit r).hom := by
      simp only [pullbackOpenSquare, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
        Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.mapIso_hom,
        Functor.map_comp, Category.assoc]
      rfl
    _ = _ := by
      rw [restrictPullback_unit t, pullbackUnit_composition r t, pullbackUnit_congr h,
        ← pullbackUnit_composition_hom s f, ← Category.assoc, ← hn]
      simp only [Category.assoc]
      rw [← restrictPullback_unit_hom s]

end HodgeLean.Foundations.Curves.Picard.LineBundles
