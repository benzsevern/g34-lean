module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartCoefficientMap

@[expose] public section

/-! # Compatibility of projective coefficient extension with chart inclusions -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory MvPolynomial HomogeneousLocalization
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (i : Fin (n + 1))

/-- Coefficient extension pulls the original coordinate open back to the same coordinate. -/
theorem map_preimage_coordinate :
    map R A n ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i) := by
  rw [map_eq, Proj.map_preimage_basicOpen]
  congr 1
  exact mvMapGraded_X R A n i

/-- Homogeneous localization with a specified image of the denominator. -/
def homogeneousChartMap
    (g : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
    (s : MvPolynomial (Fin (n + 1)) R) (t : MvPolynomial (Fin (n + 1)) A)
    (he : g s = t) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) s →+*
      Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) t :=
  HomogeneousLocalization.map g (by
    rintro x ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change t ^ k = g (s ^ k)
    rw [map_pow, he])

/-- Functoriality on a chart with its image coordinate explicitly specified. -/
theorem awayι_comp_map_of_eq
    (g : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
    (hg : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) ≤
      HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))
    {s : MvPolynomial (Fin (n + 1)) R} {t : MvPolynomial (Fin (n + 1)) A}
    (he : g s = t) {d : ℕ} (hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d)
    (ht : t ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) (hd : 0 < d) :
    Proj.awayι _ t ht hd ≫ Proj.map g hg =
      Spec.map (CommRingCat.ofHom (homogeneousChartMap R A n g s t he)) ≫
        Proj.awayι _ s hs hd := by
  subst t
  exact Proj.awayι_comp_map g hg hd s hs

/-- The canonical coefficient map on Proj restricts to the original localization map.
Source: Hartshorne, Algebraic Geometry, II.3, projective base change in standard charts. -/
@[reassoc] theorem awayι_comp_coefficientMap :
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
        (X i) (X_mem_one A n i) one_pos ≫ map R A n =
      Spec.map (CommRingCat.ofHom (chartCoefficientMap R A n i)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
          (X i) (X_mem_one R n i) one_pos :=
  awayι_comp_map_of_eq R A n (mvMapGraded R A n)
    (irrelevant_le_map_mvMapGraded R A n) (mvMapGraded_X R A n i)
    (X_mem_one R n i) (X_mem_one A n i) one_pos

#print axioms homogeneousChartMap
#print axioms awayι_comp_map_of_eq
#print axioms map_preimage_coordinate
#print axioms awayι_comp_coefficientMap
end AlgebraicGeometry.ProjSpace
