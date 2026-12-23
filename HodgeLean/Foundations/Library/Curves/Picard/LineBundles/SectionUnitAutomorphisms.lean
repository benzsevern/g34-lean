module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionUnitComparison

@[expose] public section

/-! # Actual unit automorphisms through a scheme section

Naturality of the section comparison returns the original scalar automorphism.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual section comparison is natural in module morphisms. -/
theorem sectionPullback_naturality {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (h : s ≫ p = 𝟙 X) {M N : X.Modules} (a : M ⟶ N) :
    (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback p).map a) ≫
        (sectionPullback s p h N).hom =
      (sectionPullback s p h M).hom ≫ a :=
  ((Scheme.Modules.pullbackComp s p ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    Scheme.Modules.pullbackId X).hom.naturality a)

/-- Pulling an actual unit automorphism through a section returns that automorphism. -/
theorem sectionPullback_unitAutomorphism {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (h : s ≫ p = 𝟙 X) (a : unit X ≅ unit X) :
    (pullbackUnit s).symm ≪≫ (Scheme.Modules.pullback s).mapIso
        ((pullbackUnit p).symm ≪≫ (Scheme.Modules.pullback p).mapIso a ≪≫ pullbackUnit p) ≪≫
      pullbackUnit s = a := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp]
  apply (cancel_epi ((Scheme.Modules.pullback s).map (pullbackUnit p).hom ≫
    (pullbackUnit s).hom)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc]
  simpa only [sectionPullback_unit s p h, Category.assoc] using
    sectionPullback_naturality s p h a.hom

end HodgeLean.Foundations.Curves.Picard.LineBundles
