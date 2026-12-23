module

public import HodgeLean.Foundations.Library.BaseChange.FiniteCoherentPushforward
public import HodgeLean.Foundations.Library.BaseChange.PushforwardSections
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceCoverH0

@[expose] public section

/-! # Coherent global finiteness along finite maps to projective space -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
include R n
variable {X : Scheme.{u}} (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- A coherent sheaf on a scheme finite over coordinate projective space
has finite global sections for the original structural action.
Source: Hartshorne, Algebraic Geometry, III.5.2 and II.5.8(d). -/
theorem finite_globalSections_of_finite_map :
    Module.Finite R (sectionModuleOverBase (R := R) (ι ≫ π R n) F ⊤) := by
  have := isQuasicoherent_affinePushforward ι F
  have := isFiniteType_finitePushforward ι F
  have hfin := coherent_finite_globalSections R n ((pushforward ι).obj F)
  have : Module.Finite R (sectionModuleOverBase (π R n) ((pushforward ι).obj F) ⊤) := by
    exact Eq.mp (congrArg (fun f => Module.Finite R
      (sectionModuleOverBase (R := R) f ((pushforward ι).obj F) ⊤))
      (Category.id_comp (π R n))) hfin
  let E : sectionModuleOverBase (π R n) ((pushforward ι).obj F) ⊤ ≃ₗ[R]
      sectionModuleOverBase (R := R) (ι ≫ π R n) F ⊤ := (pushforwardSectionsEquiv ι (π R n) F ⊤).trans
    ((toOModulePresheaf (R := R) (ι ≫ π R n) F).resEq (by simp))
  exact Module.Finite.equiv E

/-- Finite global sections give finite ordered H⁰ on every affine cover
of the original source, independently of the coordinate cover.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem finite_H0_anyCover_of_finite_map (K : X.OrderedAffineCover) :
    Module.Finite R ((toOModulePresheaf (R := R) (ι ≫ π R n) F).H0 K) := by
  have := finite_globalSections_of_finite_map R n ι F
  exact Module.Finite.equiv (globalSectionsEquivOrderedH0 (ι ≫ π R n) F K)

/-- The original two-chart kernel is finite for a coherent sheaf on any
scheme finite over coordinate projective space.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem finite_twoAffineH0_of_finite_map (𝒱 : X.TwoAffineOpenCover) :
    Module.Finite R (twoAffineSections (R := R) (ι ≫ π R n) 𝒱 F).H0 := by
  have := finite_globalSections_of_finite_map R n ι F
  exact Module.Finite.equiv (globalSectionsEquivTwoAffineH0 (ι ≫ π R n) 𝒱 F)

#print axioms finite_globalSections_of_finite_map
#print axioms finite_H0_anyCover_of_finite_map
#print axioms finite_twoAffineH0_of_finite_map
end AlgebraicGeometry.ProjSpace
