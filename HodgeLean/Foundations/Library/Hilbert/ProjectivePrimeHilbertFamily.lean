module

public import HodgeLean.Foundations.Library.Hilbert.ProjectivePrimeHilbertFamilyProofs

/-! # The relative Hilbert test object at a complex point

Implication from an integral closed subscheme of the fibre and ample twists
to a test family indexed by a polynomial of the subscheme dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program.G34Native (IsRelativeHilbertFamily)

namespace HodgeLean.Foundations.Library.Hilbert

/-- A reduced irreducible closed fibre subscheme with ample twists is a Hilbert family over the
complex point, with degree given by its dimension. Source: Hartshorne, Algebraic Geometry (1977), I
Theorem 7.5 and III Theorem 9.9 (citation not checked against the text); G34 v1.5, §6, proof of
Lemma 6.1 (checked against source). -/
theorem exists_isRelativeHilbertFamily_of_ample : IntegralFibreHilbertFamilies :=
  ProjectivePrimeHilbertFamilyProofs.exists_isRelativeHilbertFamily_of_ample_aux

example {S X : Scheme.{0}} (f : X ⟶ S) (t : Spec ↧ℂ ⟶ S)
    (J : (pullback f t).IdealSheafData) [IsIntegral J.subscheme]
    (twist : ℕ → X.Modules) (hample : FibreTwistsAmple f t J twist)
    (d : ℕ) (hdim : topologicalKrullDim J.subscheme = d) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree = d ∧ IsRelativeHilbertFamily f t twist P J :=
  exists_isRelativeHilbertFamily_of_ample f t J twist hample d hdim

#print axioms exists_isRelativeHilbertFamily_of_ample

end HodgeLean.Foundations.Library.Hilbert
