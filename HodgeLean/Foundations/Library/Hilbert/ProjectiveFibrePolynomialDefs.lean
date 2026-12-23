module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Fibre Hilbert polynomials of embedded projective families -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Eventual finite section dimensions after pulling back the embedded family
to a field spectrum. The module is taken over the global sections of that
spectrum, as in `HasGeometricHilbertPolynomial`.
Source: Stacks Project (2026), §33.35 (Tag 089X), checked against source. -/
def projectiveFibreSectionsMatch (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) (P : Polynomial ℚ) : Prop :=
  let X := degreeProjectiveSpace n
  let J := I.comap (productMap X t)
  let p := J.subschemeι ≫ pullback.snd X.hom s
  let j := J.subschemeι ≫ pullback.fst X.hom s
  ∃ N : ℕ, ∀ d ≥ N,
    let M := (Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d))
    Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
      (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)

/-- The locus cut out by the eventual section dimensions on residue-field fibres, with the standard
projective twist. Source: Hartshorne, Algebraic Geometry (1977), Chapter III, Theorem 9.9, citation
not checked against the text. -/
def residueFibrePolynomialLocus (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) :
    Set S.left :=
  {x | projectiveFibreSectionsMatch n I (S.left.residueField x)
    (Over.homMk (S.left.fromSpecResidueField x) rfl :
      Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S) P}

noncomputable example (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) (P : Polynomial ℚ) : Prop :=
  projectiveFibreSectionsMatch n I K t P

noncomputable example (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData) : Set S.left :=
  residueFibrePolynomialLocus n I 1

end HodgeLean.Foundations.Library.Hilbert
