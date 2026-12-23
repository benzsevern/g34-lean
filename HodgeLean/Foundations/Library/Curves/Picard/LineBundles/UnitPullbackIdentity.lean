module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.AdjunctionComparison
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback

@[expose] public section

/-! # Identity comparison for the actual structure module

The identity pullback isomorphism is identified by its coefficient-map adjoint.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual identity pullback comparison agrees with the canonical unit map. -/
theorem pullbackUnit_identity (X : Scheme) :
    ((Scheme.Modules.pullbackId X).app (unit X)).hom = (pullbackUnit (𝟙 X)).hom := by
  have hi : ((Scheme.Modules.pushforwardId X).app (unit X)).inv =
      pushforwardUnit (𝟙 X) := by
    ext U s
    rfl
  have he := homEquiv_conjugate (Adjunction.id (C := X.Modules))
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom (M := unit X) (N := unit X) (𝟙 (unit X))
  change (Scheme.Modules.pushforwardId X).inv.app (unit X) = pushforwardUnit (𝟙 X) at hi
  have hid : (Adjunction.id (C := X.Modules)).homEquiv (unit X) (unit X)
      (𝟙 (unit X)) = 𝟙 (unit X) := by
    change (𝟙 (unit X)) ≫ (𝟙 (unit X)) = 𝟙 (unit X)
    exact Category.id_comp _
  have hv : (Scheme.Modules.pullbackId X).hom.app (unit X) ≫ 𝟙 (unit X) =
      (Scheme.Modules.pullbackId X).hom.app (unit X) :=
    Category.comp_id (show (Scheme.Modules.pullback (𝟙 X)).obj (unit X) ⟶ unit X from
      (Scheme.Modules.pullbackId X).hom.app (unit X))
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv (unit X) (unit X)).injective
  rw [pullbackUnit_adjunct]
  simpa only [Scheme.Modules.conjugateEquiv_pullbackId_hom, Iso.app_hom, Iso.app_inv,
    hv, Category.id_comp, hid, hi] using he

end HodgeLean.Foundations.Curves.Picard.LineBundles
