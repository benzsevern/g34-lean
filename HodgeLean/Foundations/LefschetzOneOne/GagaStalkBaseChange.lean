module

public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! # Extension of a semilinear stalk map to scalar base change -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne
open scoped TensorProduct

/-- A specified semilinear map induces the linear comparison from the actual scalar extension. -/
def semilinearStalkBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (σ : R →+* S) (f : M →ₛₗ[σ] N) :
    letI := σ.toAlgebra
    S ⊗[R] M →ₗ[S] N := by
  letI := σ.toAlgebra
  letI : Module R N := Module.compHom N σ
  letI : IsScalarTower R S N := ⟨fun r s n ↦ mul_smul (σ r) s n⟩
  exact LinearMap.liftBaseChange S
    { __ := f.toAddMonoidHom
      map_smul' := f.map_smul' }

/-- Pure tensors retain the supplied semilinear map and scalar. -/
theorem semilinearStalkBaseChange_tmul {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (σ : R →+* S) (f : M →ₛₗ[σ] N) (s : S) (m : M) :
    letI := σ.toAlgebra
    semilinearStalkBaseChange σ f (s ⊗ₜ[R] m) = s • f m := rfl

/-- A commuting semilinear square gives the commuting tensor-base-change square. -/
theorem semilinearStalkBaseChange_naturality {R S M M' N N' : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N']
    (σ : R →+* S) (f : M →ₛₗ[σ] N) (f' : M' →ₛₗ[σ] N')
    (a : M →ₗ[R] M') (b : N →ₗ[S] N') (h : ∀ m, b (f m) = f' (a m)) :
    letI := σ.toAlgebra
    b.comp (semilinearStalkBaseChange σ f) =
      (semilinearStalkBaseChange σ f').comp (a.baseChange S) := by
  letI := σ.toAlgebra
  letI : Module R N' := Module.compHom N' σ
  letI : IsScalarTower R S N' := ⟨fun r s n ↦ mul_smul (σ r) s n⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  change b (s • f m) = s • f' (a m)
  rw [b.map_smul, h]

/-- Scalar coordinates detecting the actual semilinear map make its tensor comparison bijective. -/
theorem semilinearStalkBaseChange_bijective_of_coordinates {R S M N : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N]
    (σ : R →+* S) (f : M →ₛₗ[σ] N) (eR : M ≃ₗ[R] R) (eS : N ≃ₗ[S] S)
    (h : ∀ m, eS (f m) = σ (eR m)) :
    letI := σ.toAlgebra
    Function.Bijective (semilinearStalkBaseChange σ f) := by
  letI := σ.toAlgebra
  letI : Module R N := Module.compHom N σ
  letI : IsScalarTower R S N := ⟨fun r s n ↦ mul_smul (σ r) s n⟩
  let E := eR.baseChange R S M R ≪≫ₗ TensorProduct.AlgebraTensorModule.rid R S S ≪≫ₗ eS.symm
  have hmap : semilinearStalkBaseChange σ f = E.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    apply eS.injective
    change eS (s • f m) = eS (eS.symm (eR m • s))
    rw [eS.apply_symm_apply, eS.map_smul, h]
    change s * σ (eR m) = σ (eR m) * s
    exact mul_comm _ _
  rw [hmap]
  exact E.bijective

#print axioms semilinearStalkBaseChange_bijective_of_coordinates
#print axioms semilinearStalkBaseChange_naturality
#print axioms semilinearStalkBaseChange
#print axioms semilinearStalkBaseChange_tmul
end HodgeLean.Foundations.LefschetzOneOne
