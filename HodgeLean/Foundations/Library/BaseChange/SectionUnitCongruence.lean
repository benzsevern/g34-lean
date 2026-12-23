module

public import HodgeLean.Foundations.Library.BaseChange.SectionUnitComposition

@[expose] public section

/-! # Equality transport for the original module pullback unit -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeLean.Foundations.Library.BaseChange

/-- Equality of scheme morphisms transports the original unit, including
its section domain, through the actual pullback congruence. -/
theorem sectionUnit_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackCongr h).hom.app M).app (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullback f).obj M).presheaf.map
        (eqToHom (show g ⁻¹ᵁ U = f ⁻¹ᵁ U from h ▸ rfl)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s := by
  subst g
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (𝟙 _)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) = _
  exact congrArg (fun φ => φ
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s))
    (((Scheme.Modules.pullback f).obj M).presheaf.map_id _)

#print axioms sectionUnit_congr
end HodgeLean.Foundations.Library.BaseChange
