module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Foundations.Library.BaseChange.FiniteProjectiveSpaceCohomology

@[expose] public section

/-! # Native coherent finiteness for original projective presentations -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- An original projective presentation gives a native coordinate closed immersion
over the same coefficient spectrum.
Source: Hartshorne, Algebraic Geometry, II.3, base change of projective space. -/
theorem exists_coordinate_projective_embedding :
    ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
      IsClosedImmersion j ∧ j ≫ ProjSpace.π R n = f := by
  obtain ⟨P⟩ := IsProjective.nonempty_presentation (f := f)
  letI := P.isClosedImmersion
  refine ⟨P.ambientDimension, P.immersion ≫ (ProjSpace.projectiveSpaceIso R P.ambientDimension).hom,
    inferInstance, ?_⟩
  rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π, P.immersion_toBase]

/-- Coherent global sections are finite for the original projective structure map.
Source: Hartshorne, Algebraic Geometry, III.5.2 and III.8.8. -/
theorem projective_finite_globalSections :
    Module.Finite R (sectionModuleOverBase f M ⊤) := by
  obtain ⟨n, j, hj, hf⟩ := exists_coordinate_projective_embedding f
  letI := hj
  have h := ProjSpace.finite_globalSections_of_finite_map R n j M
  rwa [hf] at h

/-- Every ordered affine cover has finite native H⁰ for a projective coherent sheaf. -/
theorem projective_finite_H0 (K : X.OrderedAffineCover) :
    Module.Finite R ((toOModulePresheaf f M).H0 K) := by
  have := projective_finite_globalSections f M
  exact Module.Finite.equiv (globalSectionsEquivOrderedH0 f M K)

/-- The original two-chart H⁰ special case follows from general projective finiteness. -/
theorem projective_finite_twoAffineH0 (V : X.TwoAffineOpenCover) :
    Module.Finite R (twoAffineSections f V M).H0 := by
  have := projective_finite_globalSections f M
  exact Module.Finite.equiv (globalSectionsEquivTwoAffineH0 f V M)

/-- Every projective coherent sheaf has an actual affine cover with finite
native cohomology in all degrees. This uses the original structural action.
Source: Hartshorne, Algebraic Geometry, III.5.2 and III.8.8. -/
theorem projective_exists_finite_cohomology_cover :
    ∃ K : X.OrderedAffineCover,
      Module.Finite R ((toOModulePresheaf f M).H0 K) ∧
        ∀ q, Module.Finite R ((toOModulePresheaf f M).HSucc K q) := by
  obtain ⟨n, j, hj, hf⟩ := exists_coordinate_projective_embedding f
  letI := hj
  refine ⟨ProjSpace.stdCoverPullback j, ?_⟩
  have h := ProjSpace.finite_cohomology_of_finite_map R n j M
  rwa [hf] at h

#print axioms exists_coordinate_projective_embedding
#print axioms projective_finite_globalSections
#print axioms projective_finite_H0
#print axioms projective_finite_twoAffineH0
#print axioms projective_exists_finite_cohomology_cover
end AlgebraicGeometry.Scheme.Modules
