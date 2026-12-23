module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.AdjunctionComparison

@[expose] public section

/-! # Composition of the original pullback units on module sections -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Curves.Picard.LineBundles

/-- Pulling a section back twice agrees with the original unit for the
composite, under the specified pullback composition isomorphism. -/
theorem sectionUnit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U s := by
  have h := congrArg (fun φ => φ.app U s) (pullbackComp_unit f g M)
  change
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s)) =
    (((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U s) at h
  rw [h]
  exact congrArg (fun φ => φ.app ((f ≫ g) ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U s))
    ((Scheme.Modules.pullbackComp f g).app M).inv_hom_id

#print axioms sectionUnit_comp
end HodgeLean.Foundations.Library.BaseChange
