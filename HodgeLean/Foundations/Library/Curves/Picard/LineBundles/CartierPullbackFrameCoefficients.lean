module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.OpenSquareFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CartierFrameCoefficients
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackScalars

@[expose] public section

/-! # Actual pulled-back Cartier equation coefficients

The open-square frame reads precisely the image of the affine source equation.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual pulled-back unit endomorphism retains its global coefficient. -/
theorem pullbackUnitEnd_top_coefficient {X Y : Scheme} (f : X ⟶ Y)
    (a : unit Y ⟶ unit Y) :
    ((pullbackUnit f).inv ≫ (Scheme.Modules.pullback f).map a ≫ (pullbackUnit f).hom).app
        ⊤ (1 : Γ(X, ⊤)) = f.appTop (a.app ⊤ (1 : Γ(Y, ⊤))) :=
  pullbackUnitEnd_coefficient f a ⊤

/-- The actual ideal inclusion in a pulled-back Cartier frame has the mapped equation. -/
theorem cartierPullbackFrame_top_coefficient {X Y : Scheme} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.1 ≤ f ⁻¹ᵁ U.1) (a : Γ(Y, U.1)) (ha : IsRegular a)
    (hI : I.ideal U = Ideal.span {a}) :
    ((openSquareFrame f V.1.ι U.1.ι (f.resLE U.1 V.1 hVU)
        (Scheme.Hom.resLE_comp_ι f hVU).symm (idealModule I)
        (idealLocalGeneratorIso I U a ha hI)).inv ≫
      (Scheme.Modules.restrictFunctor V.1.ι).map
        ((Scheme.Modules.pullback f).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)) ≫
          (pullbackUnit f).hom) ≫
      (Scheme.Modules.restrictUnitIso V.1.ι).hom).app ⊤
        (1 : Γ(V.1.toScheme, ⊤)) =
      V.1.topIso.inv ((f.appLE U.1 V.1 hVU).hom a) := by
  rw [openSquareFrame_unitMap, pullbackUnitEnd_top_coefficient,
    idealLocalGeneratorIso_top_coefficient]
  change (f.resLE U.1 V.1 hVU).app ⊤ (U.1.topIso.inv a) =
    V.1.topIso.inv ((f.appLE U.1 V.1 hVU).hom a)
  rw [Scheme.Hom.resLE_app_top]
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
