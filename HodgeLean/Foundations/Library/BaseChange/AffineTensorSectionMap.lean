module

public import HodgeLean.Foundations.Library.BaseChange.AffineTensorEquiv

@[expose] public section

/-! # The canonical affine section map for an arbitrary ring homomorphism -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Program

/-- Extend the original pullback adjunction unit by the new base scalars. -/
def affineTensorSectionMap (R S : CommRingCat.{u}) (ε : R ⟶ S)
    (M : (Spec R).Modules) :
    letI : Algebra R S := ε.hom.toAlgebra
    S ⊗[R] ((moduleSpecΓFunctor (R := R)).obj M) →ₗ[S]
      (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map ε)).obj M) := by
  letI : Algebra R S := ε.hom.toAlgebra
  let P := (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map ε)).obj M)
  letI : Module R P := Module.compHom P ε.hom
  letI : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let η : (moduleSpecΓFunctor (R := R)).obj M →ₗ[R] P :=
    ((s2e_affine_pushforward_sections_iso R S ε).hom.app
      ((Scheme.Modules.pullback (Spec.map ε)).obj M)).hom.comp
      (((moduleSpecΓFunctor (R := R)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ε)).unit.app M)).hom)
  exact η.liftBaseChange S

/-- The specified adjunction-unit map is inverse to the tensor equivalence. -/
theorem affineTensorSectionMap_eq (R S : CommRingCat.{u}) (ε : R ⟶ S)
    (M : (Spec R).Modules) [IsIso M.fromTildeΓ] :
    letI : Algebra R S := ε.hom.toAlgebra
    affineTensorSectionMap R S ε M = (affineModuleTensorEquiv R S ε M).symm.toLinearMap := by
  letI : Algebra R S := ε.hom.toAlgebra
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul s m =>
    apply (affineModuleTensorEquiv R S ε M).injective
    change affineModuleTensorEquiv R S ε M (s • _) = _
    rw [map_smul]
    change s • affineModuleTensorEquiv R S ε M
      ((s2e_affine_pushforward_sections_iso R S ε).hom.app
        ((Scheme.Modules.pullback (Spec.map ε)).obj M)
        (((moduleSpecΓFunctor (R := R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ε)).unit.app M)) m)) = _
    rw [affineModuleTensorEquiv_unit]
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- Canonical affine base change for sections of any quasicoherent module. -/
theorem affineTensorSectionMap_bijective (R S : CommRingCat.{u}) (ε : R ⟶ S)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    letI : Algebra R S := ε.hom.toAlgebra
    Function.Bijective (affineTensorSectionMap R S ε M) := by
  letI : Algebra R S := ε.hom.toAlgebra
  rw [affineTensorSectionMap_eq]
  exact (affineModuleTensorEquiv R S ε M).symm.bijective

#print axioms affineTensorSectionMap_eq
#print axioms affineTensorSectionMap_bijective
end HodgeLean.Foundations.Library.BaseChange
