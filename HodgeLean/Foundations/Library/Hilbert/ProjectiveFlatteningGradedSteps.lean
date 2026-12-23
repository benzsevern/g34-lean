module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedStepsProofs

@[expose] public section

/-! # Graded comparison and flatness on projective charts

These affine steps supply the graded comparison and reverse-flatness inputs for
the projective flattening stratum. Relative Proj base change for the chart
identification is Stacks Project (2026), Tag 01O3, Lemma 27.16.10.

The flatness statement allows an arbitrary ideal. A degree-zero fraction has a
homogeneous numerator, and its class vanishes modulo the contracted localized
ideal precisely when a coordinate power takes that numerator into the ideal.
This describes the chart module as the filtered colimit of the tail of the
degree-piece quotients.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningGradedSteps

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In high degrees, saturation by the coordinate charts adds no homogeneous elements.
Source: Stacks Project (2026), Tag 0AG7, Lemma 30.14.3 (checked against source). -/
theorem gradedSaturationEventually (n : ℕ) {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d,
      (∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I) ↔ p.val ∈ I :=
  ProjectiveFlatteningGradedSteps.gradedSaturationEventually_aux n I hI

#print axioms gradedSaturationEventually

/-- The polynomial-to-section map is surjective in high degrees and has the chart saturation as its kernel.
Source: Stacks Project (2026), Tag 0AG7, Lemma 30.14.3 and Tag 0AG2, Equation 27.9.0.2 (checked against source). -/
theorem gradedSectionsSurjective (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ u : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d →ₗ[Γ(S.left, ⊤)]
          Γ(projectiveFlatteningSections n J d, ⊤),
        Function.Surjective u ∧
          ∀ p, u p = 0 ↔ ∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I :=
  ProjectiveFlatteningGradedSteps.gradedSectionsSurjective_aux n J I hIJ

#print axioms gradedSectionsSurjective

/-- The standard opens of the coefficient extension have the expected affine coordinate rings over the test base.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8 (checked against source). -/
theorem gradedChartCover (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J)
    (A : Type) [CommRing A] [Algebra Γ(S.left, ⊤) A] :
    let X := degreeProjectiveSpace n
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(S.left, ⊤) A)) ≫ S.left.isoSpec.inv
    let T := Over.mk (f ≫ S.hom)
    let g : T ⟶ S := Over.homMk f rfl
    let IA := Ideal.map (MvPolynomial.map (algebraMap Γ(S.left, ⊤) A)) I
    let K := J.comap (productMap X g)
    let U := fun i : Fin (n + 1) =>
      (K.subschemeι ≫ pullback.fst X.hom T.hom) ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
    IsOpenCover U ∧ ∀ i,
      ∃ e : (U i).toScheme ≅ Spec (CommRingCat.of (gradedChartQuotient n IA i)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (gradedChartMap n IA i)) =
          (U i).ι ≫ K.subschemeι ≫ pullback.snd X.hom T.hom :=
  ProjectiveFlatteningGradedSteps.gradedChartCover_aux n J I hIJ A

#print axioms gradedChartCover

/-- The localized chart quotient is flat when the tail of the homogeneous quotient consists of flat modules.
Source: Stacks Project (2026), Tag 05UT, Lemma 10.39.3 and Tag 01M3, §27.8 (checked against source). -/
theorem gradedChartRingFlat (n : ℕ) {A : Type} [CommRing A]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (D : ℕ)
    (h : ∀ d ≥ D, Module.Flat A (projectiveGradedQuotient n I d)) (i : Fin (n + 1)) :
    (gradedChartMap n I i).Flat :=
  ProjectiveFlatteningGradedSteps.gradedChartRingFlat_aux n I D h i

#print axioms gradedChartRingFlat

end ProjectiveFlatteningGradedSteps

end HodgeLean.Foundations.Library.Hilbert
