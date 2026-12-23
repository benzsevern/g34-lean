module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceCohomology
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections

@[expose] public section

/-! # Finite coherent global sections independently of the affine cover -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Coherent global sections on projective space are finite for the
original structural action, without a choice of affine cover.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_globalSections (F : (Proj 𝒜).Modules)
    [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F] :
    Module.Finite R (sectionModuleOverBase ((𝟙 (Proj 𝒜)) ≫ π R n) F ⊤) := by
  have := coherent_finite_H0 R n F
  exact Module.Finite.equiv (globalSectionsEquivOrderedH0
    ((𝟙 (Proj 𝒜)) ≫ π R n) F (stdCoverPullback (𝟙 (Proj 𝒜)))).symm

/-- Native coherent H⁰ is finite for every ordered affine cover of
projective space, through the canonical global restriction map.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_H0_anyCover (F : (Proj 𝒜).Modules)
    [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F]
    (K : (Proj 𝒜).OrderedAffineCover) :
    Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) F).H0 K) := by
  have := coherent_finite_globalSections R n F
  exact Module.Finite.equiv (globalSectionsEquivOrderedH0 ((𝟙 (Proj 𝒜)) ≫ π R n) F K)

/-- The original two-chart kernel is finite on projective space, for any
two-affine cover, as an instance of global coherent finiteness.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_twoAffineH0 (F : (Proj 𝒜).Modules)
    [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F]
    (𝒱 : (Proj 𝒜).TwoAffineOpenCover) :
    Module.Finite R (twoAffineSections ((𝟙 (Proj 𝒜)) ≫ π R n) 𝒱 F).H0 := by
  have := coherent_finite_globalSections R n F
  exact Module.Finite.equiv (globalSectionsEquivTwoAffineH0 ((𝟙 (Proj 𝒜)) ≫ π R n) 𝒱 F)

#print axioms coherent_finite_globalSections
#print axioms coherent_finite_H0_anyCover
#print axioms coherent_finite_twoAffineH0
end AlgebraicGeometry.ProjSpace
