module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismPullback
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActionSections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionUnitAutomorphisms

@[expose] public section

/-! # Adjusting actual line scalars from the base scheme

A section returns the prescribed base scalar after module pullback.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A base structure-module automorphism acts on the actual line module. -/
def baseScalarActionIso {X Y : Scheme} (p : Y ⟶ X) (L : Line Y)
    (a : unit X ≅ unit X) : L.module ≅ L.module :=
  scalarActionIso L.module
    ((pullbackUnit p).symm ≪≫ (Scheme.Modules.pullback p).mapIso a ≪≫ pullbackUnit p)

/-- The actual action along a section has the prescribed scalar in every rigidification. -/
theorem baseScalarActionIso_section {X Y : Scheme} (p : Y ⟶ X) (L : Line Y)
    (a : unit X ≅ unit X) (s : X ⟶ Y) (h : s ≫ p = 𝟙 X)
    (e : (Scheme.Modules.pullback s).obj L.module ≅ unit X) :
    (Scheme.Modules.pullback s).map (baseScalarActionIso p L a).hom ≫ e.hom =
      e.hom ≫ a.hom := by
  unfold baseScalarActionIso
  rw [scalarActionIso_pullback, sectionPullback_unitAutomorphism s p h a,
    scalarActionIso_naturality a e.hom, scalarActionIso_unit a]

end HodgeLean.Foundations.Curves.Picard.LineBundles
