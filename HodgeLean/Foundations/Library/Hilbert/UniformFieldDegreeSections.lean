module

public import HodgeLean.Foundations.Library.Hilbert.UniformFieldDegreeSectionsProofs

/-! # Uniform high-degree sections on projective field fibres

Implication from fixed Hilbert polynomial to ideal generation, higher Čech vanishing
and quotient section rank over field extensions of ℂ.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- One degree works for every field-valued fixed-polynomial closed family.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 (v1), §5,
“Use of m-Regularity”, and §2, Lemma 2.1 and Theorem 2.3 (checked against source). -/
theorem uniformFieldDegreeSections (n : ℕ) (P : Polynomial ℚ) :
    UniformHilbertDegreeFieldBound n P :=
  uniformFieldDegreeSections_aux n P

#print axioms uniformFieldDegreeSections

end HodgeLean.Foundations.Library.Hilbert
