module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientMap

@[expose] public section

/-! # The zero component of actual constant coefficient maps
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The degree-zero component of the actual constant complex coefficient map is its original presheaf coefficient map. -/
theorem constantAdditivePresheafComplexMap_zero {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    (constantAdditivePresheafComplexMap φ Y).f 0 = constantAdditivePresheafMap φ Y := by
  change ((HomologicalComplex.single (TopCat.Presheaf AddCommGrpCat.{0} Y) (.up ℕ) 0).map
    (constantAdditivePresheafMap φ Y)).f 0 = _
  rw [HomologicalComplex.single_map_f_self, CochainComplex.single₀ObjXSelf, CochainComplex.single₀ObjXSelf]
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  change constantAdditivePresheafMap φ Y ≫ 𝟙 (TopCat.Presheaf.const Y (AddCommGrpCat.of S)) = _
  exact Category.comp_id _

end HodgeLean.Foundations.Motives
