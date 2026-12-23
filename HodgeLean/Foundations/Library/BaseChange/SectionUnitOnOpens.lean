module

public import HodgeLean.Foundations.Library.BaseChange.SectionUnitCongruence

@[expose] public section

/-! # Original pullback units on specified source opens -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace HodgeLean.Foundations.Library.BaseChange

/-- Pull back an original section and restrict to a specified source open. -/
def sectionUnitOn {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(M, U) →+ Γ((Scheme.Modules.pullback f).obj M, V) :=
  (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op).hom.comp
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U).hom

/-- Restricting before or after the original unit gives the same section. -/
theorem sectionUnitOn_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U U' : Y.Opens} (hU : U' ≤ U) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U')
    (s : Γ(M, U)) :
    sectionUnitOn f M U' V hV (M.presheaf.map (homOfLE hU).op s) =
      sectionUnitOn f M U V (hV.trans ((Opens.map f.base).map (homOfLE hU)).le) s := by
  have hn := congrArg (fun φ => φ s)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).mapPresheaf.naturality
      (homOfLE hU).op)
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U')
      (M.presheaf.map (homOfLE hU).op s) =
    ((Scheme.Modules.pullback f).obj M).presheaf.map
      (((Opens.map f.base).map (homOfLE hU)).op)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) at hn
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hV).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U'
      (M.presheaf.map (homOfLE hU).op s)) = _
  rw [hn]
  exact (congrArg (fun φ => φ
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s))
    (((Scheme.Modules.pullback f).obj M).presheaf.map_comp
      (((Opens.map f.base).map (homOfLE hU)).op) (homOfLE hV).op)).symm

/-- Composition of pullbacks on specified opens retains the original unit. -/
theorem sectionUnitOn_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackComp f g).hom.app M).app W)
      (sectionUnitOn f ((Scheme.Modules.pullback g).obj M) V W hW
        (sectionUnitOn g M U V hV s)) =
      sectionUnitOn (f ≫ g) M U W
        (hW.trans ((Opens.map f.base).map (homOfLE hV)).le) s := by
  rw [show sectionUnitOn g M U V hV s =
      ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hV).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s) from rfl,
    sectionUnitOn_restrict]
  let α := (Scheme.Modules.pullbackComp f g).hom.app M
  have hn := congrArg (fun φ => φ
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U s)))
    (α.mapPresheaf.naturality
      (homOfLE (hW.trans ((Opens.map f.base).map (homOfLE hV)).le)).op)
  exact hn.trans (congrArg
    (fun z => ((Scheme.Modules.pullback (f ≫ g)).obj M).presheaf.map
      (homOfLE (hW.trans ((Opens.map f.base).map (homOfLE hV)).le)).op z)
    (sectionUnit_comp f g M U s))

#print axioms sectionUnitOn_restrict
#print axioms sectionUnitOn_comp
end HodgeLean.Foundations.Library.BaseChange
