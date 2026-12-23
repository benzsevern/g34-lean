module

public import HodgeLean.Foundations.Library.Hilbert.CoordinatePolynomialQuotient

@[expose] public section

/-! # Homogeneous preimages under coordinate projection -/
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: taking a homogeneous component commutes with the actual
coordinate projection, as seen on every polynomial coefficient.
Source: Hartshorne II.5, the graded quotient by a coordinate. -/
theorem coordinateProjection_homogeneousComponent (n d : ℕ)
    (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) :
    coordinateProjection n (homogeneousComponent d a) =
      homogeneousComponent d (coordinateProjection n a) := by
  ext u
  unfold coordinateProjection
  erw [MvPolynomial.coeff_killCompl, coeff_homogeneousComponent,
    coeff_homogeneousComponent, MvPolynomial.coeff_killCompl]
  rw [Finsupp.degree_mapDomain]

/-- Checked: a surjective homogeneous map with homogeneous-component
compatibility lifts ideal elements in their own degree.
Source: Hartshorne II.5, exactness of homogeneous quotient maps degree by degree. -/
theorem homogeneous_ideal_map_preimage {n m : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hf : Function.Surjective f)
    (hcomp : ∀ d a, f (homogeneousComponent d a) = homogeneousComponent d (f a))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (d : ℕ) (a : homogeneousSubmodule (Fin (m + 1)) ℂ d)
    (ha : a.1 ∈ I.map f.toRingHom) :
    ∃ b : homogeneousSubmodule (Fin (n + 1)) ℂ d, b.1 ∈ I ∧ f b.1 = a.1 := by
  obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom hf).mp ha
  refine ⟨⟨homogeneousComponent d b, homogeneousComponent_mem d b⟩,
    homogeneousComponent_mem_of_mem hI hb d, ?_⟩
  rw [hcomp]
  change homogeneousComponent d (f.toRingHom b) = a.1
  rw [heq]
  simpa only [homogeneousComponent_of_mem a.2, ite_true]

/-- Checked: the image of a homogeneous ideal under a degree-preserving
polynomial map is homogeneous, by transporting its homogeneous generators.
Source: Hartshorne II.5, homogeneous ideal quotients. -/
theorem homogeneous_ideal_map_homogeneous {n m : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hf : ∀ d a, a.IsHomogeneous d → (f a).IsHomogeneous d)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    (I.map f.toRingHom).IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (homogeneousSubmodule (Fin (n + 1)) ℂ) I).mp hI
  rw [hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro a ⟨b, ⟨c, hc, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := c.2
  exact ⟨d, hf d c hd⟩

/-- Checked: the raw coordinate hyperplane ideal has homogeneous preimages
in every natural degree. Saturation is not needed for this algebraic fact.
Source: Hartshorne II.5, the graded coordinate hyperplane restriction. -/
theorem coordinateProjection_ideal_homogeneous_preimage (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ))
    (d : ℕ) (a : homogeneousSubmodule (Fin (n + 1)) ℂ d)
    (ha : a.1 ∈ I.map (coordinateProjection n).toRingHom) :
    ∃ b : homogeneousSubmodule (Fin (n + 1 + 1)) ℂ d,
      b.1 ∈ I ∧ coordinateProjection n b.1 = a.1 :=
  homogeneous_ideal_map_preimage (coordinateProjection n)
    (coordinateProjection_rightInverse n).surjective
    (coordinateProjection_homogeneousComponent n) I hI d a ha

/-- The actual raw ideal in the smaller homogeneous coordinate ring. -/
def coordinateHyperplaneImageIdeal (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) := I.map (coordinateProjection n).toRingHom

/-- The raw hyperplane image is homogeneous before taking irrelevant saturation. -/
theorem coordinateHyperplaneImageIdeal_homogeneous (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ)) :
    (coordinateHyperplaneImageIdeal n I).IsHomogeneous
      (homogeneousSubmodule (Fin (n + 1)) ℂ) :=
  homogeneous_ideal_map_homogeneous (coordinateProjection n)
    (coordinateProjection_homogeneous n) I hI

#print axioms coordinateProjection_homogeneousComponent
#print axioms homogeneous_ideal_map_preimage
#print axioms homogeneous_ideal_map_homogeneous
#print axioms coordinateProjection_ideal_homogeneous_preimage
#print axioms coordinateHyperplaneImageIdeal
#print axioms coordinateHyperplaneImageIdeal_homogeneous
end HodgeLean.Foundations.Library.Hilbert
