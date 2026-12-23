module

public import HodgeLean.Foundations.Program.SchoenCycleC2AffinePullbackHelpers
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! # Normalization of the affine pullback comparison on original section values -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Program

/-- The actual affine pullback comparison carries the adjunction-unit section
value to one tensor the original section. -/
theorem affinePullbackTensor_unit_general (R S : CommRingCat.{u}) (ε : R ⟶ S)
    (N : ModuleCat R) (m : N) :
    letI : Algebra R S := ε.hom.toAlgebra
    (moduleSpecΓFunctor (R := S)).map
      ((s2e_affine_pullback_tilde_iso R S ε).hom.app N)
      ((s2e_affine_pushforward_sections_iso R S ε).hom.app
        ((Scheme.Modules.pullback (Spec.map ε)).obj (tilde N))
        (((moduleSpecΓFunctor (R := R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ε)).unit.app (tilde N)))
          ((tilde.toTildeΓNatIso (R := R)).hom.app N m))) =
      (tilde.toTildeΓNatIso (R := S)).hom.app
        ((ModuleCat.extendScalars ε.hom).obj N) ((1 : S) ⊗ₜ[R] m) := by
  letI : Algebra R S := ε.hom.toAlgebra
  let a := (tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ε))
  let b := (ModuleCat.extendRestrictScalarsAdj ε.hom).comp
    (tilde.adjunction (R := S))
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (a.ofNatIsoRight (s2e_affine_pushforward_sections_iso R S ε)) b N
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  change (tilde.adjunction (R := R)).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ε)).homEquiv _ _
        ((s2e_affine_pullback_tilde_iso R S ε).hom.app N)) ≫
      (s2e_affine_pushforward_sections_iso R S ε).hom.app
        ((tilde.functor S).obj ((ModuleCat.extendScalars ε.hom).obj N)) =
      b.unit.app N at h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h
  dsimp only [b] at h
  rw [Adjunction.comp_unit_app] at h
  exact congrArg (fun f => f m) h

#print axioms affinePullbackTensor_unit_general
end HodgeLean.Foundations.Library.BaseChange
