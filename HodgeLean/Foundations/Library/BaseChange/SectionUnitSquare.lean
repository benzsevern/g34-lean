module

public import HodgeLean.Foundations.Library.BaseChange.SectionUnitOnOpens

@[expose] public section

/-! # Commuting squares for the original section pullback units -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace HodgeLean.Foundations.Library.BaseChange

/-- Equality transport preserves a unit restricted to any common source open. -/
theorem sectionUnitOn_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackCongr h).hom.app M).app V)
      (sectionUnitOn f M U V hf s) = sectionUnitOn g M U V hg s := by
  subst g
  rfl

/-- The two paths through a commuting square give the same original section,
under the specified pullback composition and equality isomorphisms. -/
theorem sectionUnitOn_square {X Y X' Y' : Scheme.{u}}
    (f : Y ⟶ X) (j : Y' ⟶ Y) (i : X' ⟶ X) (r : Y' ⟶ X')
    (h : j ≫ f = r ≫ i) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hU' : U' ≤ i ⁻¹ᵁ U)
    (hV' : V' ≤ j ⁻¹ᵁ V) (hV'' : V' ≤ r ⁻¹ᵁ U') (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackCongr h).hom.app M).app V')
      ((((Scheme.Modules.pullbackComp j f).hom.app M).app V')
        (sectionUnitOn j ((Scheme.Modules.pullback f).obj M) V V' hV'
          (sectionUnitOn f M U V hV s))) =
    (((Scheme.Modules.pullbackComp r i).hom.app M).app V')
      (sectionUnitOn r ((Scheme.Modules.pullback i).obj M) U' V' hV''
        (sectionUnitOn i M U U' hU' s)) := by
  rw [sectionUnitOn_comp, sectionUnitOn_comp]
  exact sectionUnitOn_congr h M U V' _ _ s

#print axioms sectionUnitOn_congr
#print axioms sectionUnitOn_square
end HodgeLean.Foundations.Library.BaseChange
