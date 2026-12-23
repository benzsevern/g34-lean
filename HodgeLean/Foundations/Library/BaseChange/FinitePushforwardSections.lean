module

public import HodgeLean.Foundations.Library.BaseChange.AffineCoherentPushforward

@[expose] public section

/-! # Finite sections of coherent pushforwards -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules

/-- A finite morphism preserves finiteness of sections over each affine
open, for the original pushforward action.
Source: Hartshorne, Algebraic Geometry, II.5.8(d). -/
theorem finite_affine_sections_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(Y, U) Γ((pushforward f).obj M, U) := by
  letI : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  letI : Module Γ(X, f ⁻¹ᵁ U) Γ((pushforward f).obj M, U) :=
    inferInstanceAs (Module Γ(X, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U))
  have : Module.Finite Γ(X, f ⁻¹ᵁ U) Γ((pushforward f).obj M, U) :=
    moduleFinite_sections_of_isFiniteType M (f ⁻¹ᵁ U) (hU.preimage f)
  letI : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ((pushforward f).obj M, U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.trans Γ(X, f ⁻¹ᵁ U) Γ((pushforward f).obj M, U)

#print axioms finite_affine_sections_pushforward
end AlgebraicGeometry.Scheme.Modules
