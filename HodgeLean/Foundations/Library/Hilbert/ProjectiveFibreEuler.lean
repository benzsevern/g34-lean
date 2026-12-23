module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerProofs

/-! # Euler values on fibres of embedded projective families

Three implications transport the fibre Euler statements of
`FibreEulerConstancy` to embedded families in standard projective space over
a complex base. Over a field point, the polynomial of
`ClosedImmersionEulerPolynomial` gives the Euler values of every degree twist
and the eventual section dimensions of the fibre. Over a locally Noetherian
base with a flat family, the affine-base statement `ProjectiveFibreEulerOnSpec`
gives a locally constant Euler value of each degree twist on residue fibres,
on each affine open of the base and on the whole base.
Uniqueness of the polynomial, local constancy of the polynomial itself, and
higher cohomology ranks are outside these statements.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (ClosedImmersionEulerPolynomial ProjectiveFibreEulerOnSpec)

namespace HodgeLean.Foundations.Library.Hilbert

/-- At a field point, an implication from the closed-immersion Euler polynomial
statement: one polynomial of degree at most `n` gives the Euler value of every
degree twist on the fibre and its eventual section dimensions.
Source: Stacks Project (2026), Lemmas 33.35.14 and 33.35.16, with base change of Proj, Lemma 27.16.10. -/
theorem projectiveFibreEuler_fieldPolynomial (hE : ClosedImmersionEulerPolynomial.{0})
    (n : ℕ) {S : Over (Spec ↧ℂ)} (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      (∀ d : ℕ, ∃ χ : ℤ, (χ : ℚ) = P.eval (d : ℚ) ∧ projectiveFibreEulerValue n I K t d χ) ∧
      projectiveFibreSectionsMatch n I K t P :=
  ProjectiveFibreEulerProofs.projectiveFibreEuler_fieldPolynomial_aux hE n I K t

example (hE : ClosedImmersionEulerPolynomial.{0})
    (n : ℕ) {S : Over (Spec ↧ℂ)} (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ projectiveFibreSectionsMatch n I K t P := by
  obtain ⟨P, hP, -, hmatch⟩ := projectiveFibreEuler_fieldPolynomial hE n I K t
  exact ⟨P, hP, hmatch⟩

#print axioms projectiveFibreEuler_fieldPolynomial

/-- On an affine open of a locally Noetherian base with a flat family, an implication
from the affine-base fibre Euler statement: the Euler value of each degree twist on
residue fibres is locally constant on the open.
Source: Stacks Project (2026), Lemma 36.30.1 and Lemma 30.2.6, through the affine open's ring of sections. -/
theorem projectiveFibreEuler_affineChart (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (W : S.left.Opens) (hW : IsAffineOpen W) :
    ∃ χ : W → ℤ, IsLocallyConstant χ ∧ ∀ x : W,
      projectiveFibreEulerValue n I (S.left.residueField x.1)
        (Over.homMk (S.left.fromSpecResidueField x.1) rfl :
          Over.mk (S.left.fromSpecResidueField x.1 ≫ S.hom) ⟶ S) d (χ x) :=
  ProjectiveFibreEulerProofs.projectiveFibreEuler_affineChart_aux hE n d S I hflat W hW

example (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (W : S.left.Opens) (hW : IsAffineOpen W) :
    ∃ χ : W → ℤ, IsLocallyConstant χ := by
  obtain ⟨χ, hχ, -⟩ := projectiveFibreEuler_affineChart hE n d S I hflat W hW
  exact ⟨χ, hχ⟩

#print axioms projectiveFibreEuler_affineChart

/-- Over a locally Noetherian base with a flat family, an implication from the
affine-base fibre Euler statement: the Euler value of each degree twist on
residue fibres is locally constant.
Source: Stacks Project (2026), Lemma 36.32.2 (Tag 0B9T), local on the base through Lemma 36.30.1. -/
theorem projectiveFibreEuler_locallyConstant (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ χ : S.left → ℤ, IsLocallyConstant χ ∧ ∀ x : S.left,
      projectiveFibreEulerValue n I (S.left.residueField x)
        (Over.homMk (S.left.fromSpecResidueField x) rfl :
          Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S) d (χ x) :=
  ProjectiveFibreEulerProofs.projectiveFibreEuler_locallyConstant_aux hE n d S I hflat

example (hE : ProjectiveFibreEulerOnSpec.{0})
    (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ χ : S.left → ℤ, IsLocallyConstant χ := by
  obtain ⟨χ, hχ, -⟩ := projectiveFibreEuler_locallyConstant hE n d S I hflat
  exact ⟨χ, hχ⟩

#print axioms projectiveFibreEuler_locallyConstant

end HodgeLean.Foundations.Library.Hilbert
