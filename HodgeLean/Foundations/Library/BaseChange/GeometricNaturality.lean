module

public import HodgeLean.Foundations.Library.BaseChange.GeometricSectionMap

@[expose] public section

/-! # Geometric scalar comparison commutes with original restrictions -/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
  (p : Y ⟶ X) (h : p ≫ f = g ≫ Scheme.TwoAffineOpenCover.specMap R A)

/-- The actual section comparison is compatible with restriction on both
schemes, including their original structural scalar actions. -/
theorem geometricSectionComparison_restrict (M : X.Modules) {U V : X.Opens}
    (hVU : V ≤ U) :
    (sectionRestrictionOverBase g ((pullback p).obj M) (p.preimage_mono hVU)).comp
      (geometricSectionComparison f g p h M U) =
    (geometricSectionComparison f g p h M V).comp
      ((sectionRestrictionOverBase f M hVU).baseChange A) := by
  letI : Module R (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ V)) :=
    Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A
      (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ V)) :=
    IsScalarTower.of_compHom R A _
  apply TensorProduct.AlgebraTensorModule.ext
  intro a s
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    geometricSectionComparison_tmul]
  rw [LinearMap.map_smul]
  apply congrArg (fun z => a • z)
  have hn := ((pullbackPushforwardAdjunction p).unit.app M).mapPresheaf.naturality
    (homOfLE hVU).op
  exact (ConcreteCategory.congr_hom hn s).symm

#print axioms geometricSectionComparison_restrict
end AlgebraicGeometry.Scheme.Modules
