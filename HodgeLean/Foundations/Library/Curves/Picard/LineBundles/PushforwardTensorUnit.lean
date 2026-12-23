module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback

@[expose] public section

/-! # Actual tensor unit comparison under pushforward

The section formula identifies multiplication by the transported scalar.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual pushforward tensor comparison preserves the left unit action. -/
theorem pushforwardTensorHom_leftUnit {X Y : Scheme} (f : X ⟶ Y) (M : X.Modules) :
    tensorMap (pushforwardUnit f) (𝟙 ((Scheme.Modules.pushforward f).obj M)) ≫
        pushforwardTensorHom f (unit X) M ≫
        (Scheme.Modules.pushforward f).map (tensorUnit M).hom =
      (tensorUnit ((Scheme.Modules.pushforward f).obj M)).hom := by
  apply tensor_hom_ext
  intro U s t
  change (tensorUnit M).hom.app (f ⁻¹ᵁ U)
      ((pushforwardTensorHom f (unit X) M).app U
        ((tensorMap (pushforwardUnit f) (𝟙 ((Scheme.Modules.pushforward f).obj M))).app U
          (tensorSection (unit Y) ((Scheme.Modules.pushforward f).obj M) U s t))) = _
  rw [tensorMap_section, pushforwardTensorHom_section, tensorUnit_section]
  change (f.app U s) • (show Γ(M, f ⁻¹ᵁ U) from t) =
    (tensorUnit ((Scheme.Modules.pushforward f).obj M)).hom.app U
      (tensorSection (unit Y) ((Scheme.Modules.pushforward f).obj M) U s t)
  rw [tensorUnit_section]
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
