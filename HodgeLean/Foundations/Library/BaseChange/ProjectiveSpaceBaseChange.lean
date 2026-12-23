module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartBaseChange
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartMapGeometry

@[expose] public section

/-! # Projective coefficient extension is geometric base change -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- The coordinate chart of coefficient extension is the actual inverse-image chart. -/
theorem chartMap_isPullback (i : Fin (n + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartCoefficientMap R A n i)))
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
        (X i) (X_mem_one A n i) one_pos)
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (X i) (X_mem_one R n i) one_pos)
      (map R A n) := by
  apply IsOpenImmersion.isPullback
  · exact awayι_comp_coefficientMap R A n i
  · rw [Proj.opensRange_awayι, Proj.opensRange_awayι, map_preimage_coordinate]

/-- Projective space commutes with coefficient extension, with the original
polynomial coefficient map and original structure morphisms.
Source: Hartshorne, Algebraic Geometry, II.3, base change of projective space. -/
theorem coefficientExtension_isPullback :
    IsPullback (map R A n) (π A n) (π R n)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (affineOpenCover R n).openCover
  intro i
  let e := (chartMap_isPullback R A n i).flip.isoPullback
  apply (chartCoefficient_isPullback R A n i).flip.of_iso e
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (chartMap_isPullback R A n i).flip.isoPullback_hom_snd.symm
  · change Spec.map (CommRingCat.ofHom (algebraMap A _)) =
      e.hom ≫ (CategoryTheory.Limits.pullback.fst _ _ ≫ π A n)
    rw [← Category.assoc, IsPullback.isoPullback_hom_fst, awayι_comp_π]
  · exact (awayι_comp_π R n i).symm
  · rfl

#print axioms chartMap_isPullback
#print axioms coefficientExtension_isPullback
end AlgebraicGeometry.ProjSpace
