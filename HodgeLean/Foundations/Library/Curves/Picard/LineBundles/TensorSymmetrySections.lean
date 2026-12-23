module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorComparisons
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorSections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorUnitSections

@[expose] public section

/-! # Actual symmetry and right unit on tensor sections

Pure tensor sections identify the canonical symmetry and right multiplication maps.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual tensor symmetry exchanges pure tensor sections. -/
theorem tensorSymmetry_section {X : Scheme} (M N : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (tensorSymmetry M N).hom.app U (tensorSection M N U s t) = tensorSection N M U t s := by
  have hn := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality
    (BraidedCategory.braiding
      (show PresheafOfModulesOfCommRing X.presheaf from M.val)
      (show PresheafOfModulesOfCommRing X.presheaf from N.val)).hom
  have hh := congrArg (fun h => h.app (Opposite.op U) (s ⊗ₜ[Γ(X, U)] t)) hn
  exact hh.symm

/-- Actual tensor symmetry is natural in the two module morphisms. -/
theorem tensorSymmetry_naturality {X : Scheme} {M N P Q : X.Modules}
    (f : M ⟶ N) (g : P ⟶ Q) :
    tensorMap f g ≫ (tensorSymmetry N Q).hom =
      (tensorSymmetry M P).hom ≫ tensorMap g f := by
  apply tensor_hom_ext
  intro U s t
  change (tensorSymmetry N Q).hom.app U
      ((tensorMap f g).app U (tensorSection M P U s t)) =
    (tensorMap g f).app U ((tensorSymmetry M P).hom.app U (tensorSection M P U s t))
  rw [tensorMap_section, tensorSymmetry_section, tensorSymmetry_section, tensorMap_section]

/-- Actual right unit multiplication reads the scalar in a pure tensor section. -/
theorem tensorRightUnit_section {X : Scheme} (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) (r : Γ(X, U)) :
    (tensorRightUnit M).hom.app U (tensorSection M (unit X) U s r) = r • s := by
  change (tensorUnit M).hom.app U
    ((tensorSymmetry M (unit X)).hom.app U (tensorSection M (unit X) U s r)) = _
  rw [tensorSymmetry_section, tensorUnit_section]

/-- The actual right tensor unit is natural in module morphisms. -/
theorem tensorRightUnit_naturality {X : Scheme} {M N : X.Modules} (h : M ⟶ N) :
    tensorMap h (𝟙 (unit X)) ≫ (tensorRightUnit N).hom = (tensorRightUnit M).hom ≫ h := by
  apply tensor_hom_ext
  intro U s r
  change (tensorRightUnit N).hom.app U
      ((tensorMap h (𝟙 (unit X))).app U (tensorSection M (unit X) U s r)) =
    h.app U ((tensorRightUnit M).hom.app U (tensorSection M (unit X) U s r))
  rw [tensorMap_section, tensorRightUnit_section, tensorRightUnit_section,
    Scheme.Modules.Hom.app_smul]
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
