module

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
import HodgeLean.Foundations.Library.Families.SquareZeroInversionNorm
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesRigidify
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_dual_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_CategoryTheory_MonoidalCategory_nonempty_iso_of_tensor_iso_tensorUnit

/-! # Proof target for tensor squares over an affine square-zero base -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalCategory
open HodgeLean.Foundations.Program (RelativeAbelianScheme)

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquare

set_option maxHeartbeats 400000 in
public theorem tensor_square_iso_of_symmetric_lifts_of_affine_square_zero_aux
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hsq : σ.ker ^ 2 = ⊥)
    {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀} (h : IsPullback r p₀ A.total.hom σ)
    (M N : A.total.left.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    (heM : Nonempty ((Scheme.Modules.pullback η[A.total].left).obj M ≅ 𝟙_ S.Modules))
    (heN : Nonempty ((Scheme.Modules.pullback η[A.total].left).obj N ≅ 𝟙_ S.Modules))
    (hiM : Nonempty ((Scheme.Modules.pullback ι[A.total].left).obj M ≅ M))
    (hiN : Nonempty ((Scheme.Modules.pullback ι[A.total].left).obj N ≅ N))
    (h₀ : Nonempty ((Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)) :
    Nonempty (M ⊗ M ≅ N ⊗ N) := by
  obtain ⟨e₀⟩ := h₀
  obtain ⟨eiM⟩ := hiM
  obtain ⟨eiN⟩ := hiN
  let D := Scheme.Modules.dual N
  let P := M ⊗ D
  obtain ⟨hD, ⟨ev⟩⟩ := hN.dual_monoidalV2
  have eReduction : (Scheme.Modules.pullback r).obj P ≅ 𝟙_ X₀.Modules :=
    Scheme.Modules.pullbackTensorObjIso r M D ≪≫ tensorIso e₀ (Iso.refl _) ≪≫
      (Scheme.Modules.pullbackTensorObjIso r N D).symm ≪≫
      (Scheme.Modules.pullback r).mapIso ev ≪≫ Scheme.Modules.pullbackTensorUnitObjIso r
  obtain ⟨eNorm⟩ := SquareZeroInversionNorm.nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction
    A hsq h P (hM.tensor_monoidalV2 hD) ⟨eReduction⟩
  let i := ι[A.total].left
  obtain ⟨eiD⟩ := hN.pullback_dual_monoidalV2 i
  have eSymmetry : (Scheme.Modules.pullback i).obj P ≅ P :=
    Scheme.Modules.pullbackTensorObjIso i M D ≪≫
      tensorIso eiM (eiD ≪≫ Scheme.Modules.dualMapIso eiN)
  have eSquare : P ⊗ P ≅ 𝟙_ A.total.left.Modules :=
    tensorIso (Iso.refl P) eSymmetry.symm ≪≫ eNorm
  have interchange (L : A.total.left.Modules) :
      (L ⊗ D) ⊗ (L ⊗ D) ≅ (L ⊗ L) ⊗ (D ⊗ D) :=
    Functor.Monoidal.μIso (tensor A.total.left.Modules) (L, D) (L, D)
  exact nonempty_iso_of_tensor_iso_tensorUnit (Iso.refl (D ⊗ D))
    ⟨(β_ (D ⊗ D) (M ⊗ M)) ≪≫ (interchange M).symm ≪≫ eSquare⟩
    ⟨(β_ (D ⊗ D) (N ⊗ N)) ≪≫ (interchange N).symm ≪≫
      tensorIso ev ev ≪≫ λ_ (𝟙_ A.total.left.Modules)⟩

#print axioms tensor_square_iso_of_symmetric_lifts_of_affine_square_zero_aux

end HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquare
