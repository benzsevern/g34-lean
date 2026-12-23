module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceH0
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeOfFiniteSections

@[expose] public section

/-! # Coherence of finite native direct sums -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite direct sum of quasicoherent modules is quasicoherent.
Source: Hartshorne, Algebraic Geometry, II.5.7. -/
theorem isQuasicoherent_finite_biproduct {X : Scheme.{u}}
    {J : Type u} [Finite J] (A : J → X.Modules) [∀ j, (A j).IsQuasicoherent] :
    (⨁ A).IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let T := restrictFunctor hU.fromSpec
  let B : J → (Spec (.of Γ(X, U))).Modules := fun j => T.obj (A j)
  let G : J → ModuleCat Γ(X, U) := fun j => (moduleSpecΓFunctor).obj (B j)
  let e : ∀ j, (tilde.functor (.of Γ(X, U))).obj (G j) ≅ B j :=
    fun j => asIso (fromTildeΓ (B j))
  have : PreservesBiproduct G (tilde.functor (.of Γ(X, U))) :=
    preservesBiproduct_of_preservesCoproduct _
  have : PreservesBiproduct A T := preservesBiproduct_of_preservesCoproduct _
  let E : (tilde.functor (.of Γ(X, U))).obj (⨁ G) ≅ T.obj (⨁ A) :=
    (tilde.functor (.of Γ(X, U))).mapBiproduct G ≪≫
      biproduct.mapIso e ≪≫ (T.mapBiproduct A).symm
  exact (SheafOfModules.isQuasicoherent (Spec (.of Γ(X, U))).ringCatSheaf).prop_of_iso
    E (by infer_instance)

/-- Finite direct sums of coherent modules are finite type, using their
original affine section modules.
Source: Hartshorne, Algebraic Geometry, II.5.7. -/
theorem isFiniteType_finite_biproduct {X : Scheme.{u}}
    {J : Type u} [Finite J] (A : J → X.Modules)
    [∀ j, (A j).IsQuasicoherent] [∀ j, (A j).IsFiniteType] :
    (⨁ A).IsFiniteType := by
  have : (⨁ A).IsQuasicoherent := isQuasicoherent_finite_biproduct A
  apply isFiniteType_of_finite_affine_sections
  intro U hU
  have (j : J) : Module.Finite Γ(X, U) Γ(A j, U) :=
    moduleFinite_sections_of_isFiniteType (A j) U hU
  exact Module.Finite.equiv (biproductSectionsEquiv J A U).symm

#print axioms isQuasicoherent_finite_biproduct
#print axioms isFiniteType_finite_biproduct
end AlgebraicGeometry.Scheme.Modules
