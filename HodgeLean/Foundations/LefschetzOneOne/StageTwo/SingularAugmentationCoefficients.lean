module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularSheafConstantCoefficients

@[expose] public section

/-! Coefficient naturality of the actual singular resolution augmentation. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The singular resolution augmentation commutes with the literal constant-sheaf coefficient map.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem augmentation_coefficient_square {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat X)).map
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom f)) ≫
        constantsToSingularCochainSheafComplex S X =
    constantsToSingularCochainSheafComplex R X ≫ sheafComplexCoefficients f X := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    constantsToSingularCochainSheafComplex, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact constantSheaf_coefficient_square f X

#print axioms augmentation_coefficient_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
