module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeOfFiniteSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeAffineSections
public import HodgeLean.Foundations.Program.SchoenCycleS3AffinePullback
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public section

/-! # Coherent pushforward for morphisms of affine spectra -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules
variable {R S : CommRingCat.{u}} (ε : R ⟶ S)

/-- Pushforward along a morphism of spectra preserves quasicoherence,
by the existing localization criterion for the actual tilde counit.
Source: Hartshorne, Algebraic Geometry, II.5.8(c). -/
theorem isQuasicoherent_specPushforward (M : (Spec S).Modules)
    [M.IsQuasicoherent] : ((pushforward (Spec.map ε)).obj M).IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
  exact isIso_fromTildeΓ_pushforward ε M

/-- Finite-type quasicoherent sheaves on a spectrum have finite global
sections for the canonical action of the original coefficient ring.
Source: Hartshorne, Algebraic Geometry, II.5.5. -/
theorem finite_moduleSpecΓ_of_coherent (M : (Spec S).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite S ((moduleSpecΓFunctor (R := S)).obj M) := by
  have hfin := moduleFinite_sections_of_isFiniteType M ⊤ (isAffineOpen_top (Spec S))
  have : Module.Finite Γ(Spec S, (𝟙 (Spec S)) ''ᵁ ⊤)
      Γ(M, (𝟙 (Spec S)) ''ᵁ ⊤) := by
    exact Eq.mpr (congrArg (fun U : (Spec S).Opens =>
      Module.Finite Γ(Spec S, U) Γ(M, U)) (Scheme.Hom.id_image ⊤)) hfin
  have := moduleFinite_moduleSpecΓ_restrict_of_finite_sections M (𝟙 (Spec S))
  exact Module.Finite.equiv
    (((moduleSpecΓFunctor (R := S)).mapIso (restrictFunctorId.app M)).toLinearEquiv)

/-- A finite morphism of spectra pushes a coherent native module to a
coherent native module. The section comparison is the original affine
pushforward comparison and restriction of scalars.
Source: Hartshorne, Algebraic Geometry, II.5.8(d). -/
theorem isFiniteType_specPushforward (M : (Spec S).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (hε : ε.hom.Finite) :
    ((pushforward (Spec.map ε)).obj M).IsFiniteType := by
  have := isQuasicoherent_specPushforward ε M
  letI : Algebra R S := ε.hom.toAlgebra
  have : Module.Finite R S := hε
  have := finite_moduleSpecΓ_of_coherent M
  let A := (moduleSpecΓFunctor (R := S)).obj M
  letI : Module R A := Module.compHom A ε.hom
  letI : IsScalarTower R S A := IsScalarTower.of_compHom R S A
  have hfinA : Module.Finite R A := Module.Finite.trans S A
  have : Module.Finite R ((ModuleCat.restrictScalars ε.hom).obj A) := hfinA
  have : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj
      ((pushforward (Spec.map ε)).obj M)) :=
    Module.Finite.equiv (M := (ModuleCat.restrictScalars ε.hom).obj A) ((HodgeLean.Foundations.Program.s2e_affinePushforwardGammaIso ε).app M).symm.toLinearEquiv
  exact isFiniteType_of_finite_moduleSpecΓ _

#print axioms isQuasicoherent_specPushforward
#print axioms finite_moduleSpecΓ_of_coherent
#print axioms isFiniteType_specPushforward
end AlgebraicGeometry.Scheme.Modules
