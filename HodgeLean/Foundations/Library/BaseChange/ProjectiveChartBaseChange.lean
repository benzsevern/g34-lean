module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartCoefficientMap
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

/-! # Base change of standard projective charts -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (i : Fin (n + 1))
local notation "GR" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "GA" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "J" => {j : Fin (n + 1) // j ≠ i}

/-- Standard chart coefficient extension is a pushout with the original structural maps.
Source: Hartshorne, Algebraic Geometry, II.3, affine base change. -/
theorem chartCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R (Away GR (X i))))
      (CommRingCat.ofHom (algebraMap A (Away GA (X i))))
      (CommRingCat.ofHom (chartCoefficientMap R A n i)) := by
  have h := CommRingCat.isPushout_of_isPushout R A (MvPolynomial J R) (MvPolynomial J A)
  apply h.of_iso (Iso.refl _) (Iso.refl _)
    (chartPolynomialEquiv R n i).symm.toRingEquiv.toCommRingCatIso
    (chartPolynomialEquiv A n i).symm.toRingEquiv.toCommRingCatIso
  · rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (chartPolynomialEquiv R n i).symm.commutes r
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (chartPolynomialEquiv A n i).symm.commutes a
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    apply (chartPolynomialEquiv A n i).injective
    change chartPolynomialEquiv A n i
        ((chartPolynomialEquiv A n i).symm (MvPolynomial.map (algebraMap R A) p)) =
      chartPolynomialEquiv A n i
        (chartCoefficientMap R A n i ((chartPolynomialEquiv R n i).symm p))
    rw [AlgEquiv.apply_symm_apply]
    have he := DFunLike.congr_fun (chartCoefficientMap_polynomial R A n i)
      ((chartPolynomialEquiv R n i).symm p)
    change MvPolynomial.map (algebraMap R A) p =
      chartDehomogenize A n i (chartCoefficientMap R A n i ((chartPolynomialEquiv R n i).symm p))
    change chartDehomogenize A n i (chartCoefficientMap R A n i ((chartPolynomialEquiv R n i).symm p)) =
      MvPolynomial.map (algebraMap R A) ((chartPolynomialEquiv R n i) ((chartPolynomialEquiv R n i).symm p)) at he
    rw [AlgEquiv.apply_symm_apply] at he
    exact he.symm

/-- The actual spectra of homogeneous chart rings form the base-change square. -/
theorem chartCoefficient_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap A (Away GA (X i)))))
      (Spec.map (CommRingCat.ofHom (chartCoefficientMap R A n i)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Away GR (X i))))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (chartCoefficient_isPushout R A n i)

#print axioms chartCoefficient_isPushout
#print axioms chartCoefficient_isPullback
end AlgebraicGeometry.ProjSpace
