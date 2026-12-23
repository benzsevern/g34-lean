module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ModuleOpenSquares

@[expose] public section

/-! # Actual frame coefficients in open scheme squares

The specified frame is transported through the literal module comparison.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Transport a prescribed actual frame across a square with open vertical morphisms. -/
def openSquareFrame {X Y X' Y' : Scheme} (f : X ⟶ Y)
    (s : X' ⟶ X) (t : Y' ⟶ Y) (r : X' ⟶ Y')
    [IsOpenImmersion s] [IsOpenImmersion t] (h : s ≫ f = r ≫ t)
    (M : Y.Modules) (e : M.restrict t ≅ unit Y') :
    ((Scheme.Modules.pullback f).obj M).restrict s ≅ unit X' :=
  (pullbackOpenSquare f s t r h).app M ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫ pullbackUnit r

/-- The actual coefficient of a unit-valued map transports through its open-square frame. -/
theorem openSquareFrame_unitMap {X Y X' Y' : Scheme} (f : X ⟶ Y)
    (s : X' ⟶ X) (t : Y' ⟶ Y) (r : X' ⟶ Y')
    [IsOpenImmersion s] [IsOpenImmersion t] (h : s ≫ f = r ≫ t)
    (M : Y.Modules) (e : M.restrict t ≅ unit Y') (m : M ⟶ unit Y) :
    (openSquareFrame f s t r h M e).inv ≫
        (Scheme.Modules.restrictFunctor s).map
          ((Scheme.Modules.pullback f).map m ≫ (pullbackUnit f).hom) ≫
        (Scheme.Modules.restrictUnitIso s).hom =
      (pullbackUnit r).inv ≫ (Scheme.Modules.pullback r).map
        (e.inv ≫ (Scheme.Modules.restrictFunctor t).map m ≫
          (Scheme.Modules.restrictUnitIso t).hom) ≫ (pullbackUnit r).hom := by
  have hn : (Scheme.Modules.restrictFunctor s).map ((Scheme.Modules.pullback f).map m) ≫
      ((pullbackOpenSquare f s t r h).app (unit Y)).hom =
    ((pullbackOpenSquare f s t r h).app M).hom ≫
      (Scheme.Modules.pullback r).map ((Scheme.Modules.restrictFunctor t).map m) :=
    (pullbackOpenSquare f s t r h).hom.naturality m
  apply (cancel_epi (openSquareFrame f s t r h M e).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  simp only [openSquareFrame, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc]
  rw [← pullbackOpenSquare_unit f s t r h, ← Category.assoc, hn]
  simp only [Category.assoc]

end HodgeLean.Foundations.Curves.Picard.LineBundles
