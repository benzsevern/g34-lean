module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionPullback
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitComparisonForms
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullbackIdentity

@[expose] public section

/-! # The structure module through an actual section

Composition and identity identify the section comparison with the two unit maps.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual section comparison retains the canonical structure-module trivializations. -/
theorem sectionPullback_unit {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (h : s ≫ p = 𝟙 X) :
    (sectionPullback s p h (unit X)).hom =
      (Scheme.Modules.pullback s).map (pullbackUnit p).hom ≫ (pullbackUnit s).hom := by
  simp only [sectionPullback, Iso.trans_hom]
  rw [pullbackUnit_identity, pullbackUnit_congr h, pullbackUnit_composition_hom]

end HodgeLean.Foundations.Curves.Picard.LineBundles
