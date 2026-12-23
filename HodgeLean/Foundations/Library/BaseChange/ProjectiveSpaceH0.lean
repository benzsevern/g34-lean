module

public import HodgeLean.Foundations.Library.BaseChange.TensorGlobalSection

@[expose] public section

/-! # Finite native H⁰ of every coherent sheaf on projective space -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory MonoidalCategory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Multiplication by the coordinate powers jointly detects native degree-zero
cocycles. Each coordinate is a frame on its own standard chart.
Source: Hartshorne, Algebraic Geometry, II.5, standard affine cover of projective space. -/
theorem coordinateTwist_H0_jointly_injective (F : (Proj 𝒜).Modules) (d : ℕ) :
    Function.Injective (LinearMap.pi (fun j : Fin (n + 1) =>
      (toOModulePresheafHom ((𝟙 (Proj 𝒜)) ≫ π R n)
        (tensorGlobalSectionHom F (tensorPowSection (twistingCoordinateSection R n j) d))).toAffHom.H0Map
          (stdCoverPullback (𝟙 (Proj 𝒜))))) := by
  intro z w h
  apply Subtype.ext
  funext s
  let i := (s.val 0).down
  have hlocal : (stdCoverPullback (𝟙 (Proj 𝒜))).inter s ≤
      twistingCover R n (ULift.up i) :=
    (stdCoverPullback (𝟙 (Proj 𝒜))).inter_le s 0
  have heq := congrFun (congrArg Subtype.val (congrFun h i)) s
  exact ((isFrameOn_twistingCoordinateSection R n i).tensorPowSection_monoidalV2 d
    |>.bijective_tensorSections F le_top hlocal).1 heq

/-- Every coherent native sheaf on projective space has finite H⁰ for the
actual ordered standard Čech cover and the original base-ring action.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_H0 [IsNoetherianRing R] (F : (Proj 𝒜).Modules)
    [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F] :
    Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) F).H0
      (stdCoverPullback (𝟙 (Proj 𝒜)))) := by
  obtain ⟨d, hd⟩ := exists_twisting_bound_finite_H0 R n F
  have := hd d le_rfl
  exact Module.Finite.of_injective _ (coordinateTwist_H0_jointly_injective R n F d)

#print axioms coordinateTwist_H0_jointly_injective
#print axioms coherent_finite_H0
end AlgebraicGeometry.ProjSpace
