module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PushforwardTensor

@[expose] public section

/-! # Composition of pushforward tensor comparisons

The comparison follows the actual equality of inverse-image sections.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Tensor sections multiply compatibly under two actual module pushforwards. -/
theorem iteratedPushforwardTensor_section {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : X.Modules) (U : Z.Opens)
    (s : Γ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M), U))
    (t : Γ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj N), U)) :
    (pushforwardTensorHom f M N).app (g ⁻¹ᵁ U)
      ((pushforwardTensorHom g ((Scheme.Modules.pushforward f).obj M)
        ((Scheme.Modules.pushforward f).obj N)).app U
          (tensorSection ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M))
            ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj N)) U s t)) =
      tensorSection M N (f ⁻¹ᵁ (g ⁻¹ᵁ U)) s t := by
  have hg := pushforwardTensorHom_section g ((Scheme.Modules.pushforward f).obj M)
    ((Scheme.Modules.pushforward f).obj N) U s t
  exact (congrArg ((pushforwardTensorHom f M N).app (g ⁻¹ᵁ U)) hg).trans
    (pushforwardTensorHom_section f M N (g ⁻¹ᵁ U) s t)

/-- Tensor multiplication is compatible with composition of actual module pushforwards. -/
theorem pushforwardTensorHom_composition {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : X.Modules) :
    tensorMap ((Scheme.Modules.pushforwardComp f g).app M).hom
        ((Scheme.Modules.pushforwardComp f g).app N).hom ≫
        pushforwardTensorHom (f ≫ g) M N =
      pushforwardTensorHom g ((Scheme.Modules.pushforward f).obj M)
        ((Scheme.Modules.pushforward f).obj N) ≫
        (Scheme.Modules.pushforward g).map (pushforwardTensorHom f M N) ≫
        ((Scheme.Modules.pushforwardComp f g).app (tensor M N)).hom := by
  apply tensor_hom_ext
  intro U s t
  have ha := tensorMap_section ((Scheme.Modules.pushforwardComp f g).app M).hom
    ((Scheme.Modules.pushforwardComp f g).app N).hom U s t
  have hb := pushforwardTensorHom_section (f ≫ g) M N U
    ((((Scheme.Modules.pushforwardComp f g).app M).hom).app U s)
    ((((Scheme.Modules.pushforwardComp f g).app N).hom).app U t)
  have hc := iteratedPushforwardTensor_section f g M N U s t
  exact ((congrArg ((pushforwardTensorHom (f ≫ g) M N).app U) ha).trans hb).trans hc.symm

end HodgeLean.Foundations.Curves.Picard.LineBundles
