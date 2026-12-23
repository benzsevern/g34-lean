module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CartierFrames

@[expose] public section

/-! # Actual scalar of a Cartier ideal frame

The affine equation is retained by the kernel inclusion in the generator frame.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual ideal inclusion in its generator frame has the specified global coefficient. -/
theorem idealLocalGeneratorIso_top_coefficient {X : Scheme} (I : X.IdealSheafData)
    (U : X.affineOpens) (a : Γ(X, U.1)) (ha : IsRegular a)
    (hI : I.ideal U = Ideal.span {a}) :
    ((idealLocalGeneratorIso I U a ha hI).inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)) ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom).app ⊤
        (1 : Γ(U.1.toScheme, ⊤)) = U.1.topIso.inv a := by
  have haI : a ∈ I.ideal U := by rw [hI]; exact Ideal.mem_span_singleton_self a
  change (U.1.ι.appIso ⊤).hom
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).val.app
        (Opposite.op (U.1.ι ''ᵁ ⊤))
          ((localSectionHom (idealModule I) U.1 (idealSection I U a haI)).val.app
            (Opposite.op ⊤) (1 : Γ(U.1.toScheme, ⊤)))) = _
  rw [idealSectionHom_inclusion]
  simp only [map_one, one_mul, Scheme.Opens.ι_appIso, Iso.refl_hom, CommRingCat.id_apply]
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
