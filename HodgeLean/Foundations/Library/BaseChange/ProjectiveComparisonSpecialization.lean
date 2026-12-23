module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveCoherentFiniteness

@[expose] public section

/-! # Recovering coordinate-space finiteness from arbitrary projective finiteness -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (n : ℕ)

/-- Coordinate polynomial projective space has an original projective presentation.
Source: Hartshorne, Algebraic Geometry, II.3, projective space over a base. -/
theorem coordinate_projection_isProjective : IsProjective (π R n) := by
  refine ⟨⟨{ ambientDimension := n
             immersion := (projectiveSpaceIso R n).inv
             immersion_toBase := ?_ }⟩⟩
  exact projectiveSpaceComparison_toBase R n

/-- The previous coordinate-space global finiteness theorem is recovered
from finiteness for arbitrary projective presentations.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_globalSections_from_projective [IsNoetherianRing R]
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) M]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) M] :
    Module.Finite R (sectionModuleOverBase (π R n) M ⊤) := by
  have := coordinate_projection_isProjective R n
  exact projective_finite_globalSections (π R n) M

/-- The original two-chart H⁰ case is recovered through the same general theorem. -/
theorem coherent_finite_twoAffineH0_from_projective [IsNoetherianRing R]
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) M]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) M]
    (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).TwoAffineOpenCover) :
    Module.Finite R (twoAffineSections (π R n) V M).H0 := by
  have := coordinate_projection_isProjective R n
  exact projective_finite_twoAffineH0 (π R n) M V

#print axioms coordinate_projection_isProjective
#print axioms coherent_finite_globalSections_from_projective
#print axioms coherent_finite_twoAffineH0_from_projective
end AlgebraicGeometry.ProjSpace
