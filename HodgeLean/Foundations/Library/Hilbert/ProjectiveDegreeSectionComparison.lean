module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveDegreeSectionComparisonProofs

/-! # The degree-`d` sections of `𝒪(d)` on `ℙⁿ × T` are free on the monomial basis

For every scheme `T` over `Spec ℂ`, the comparison `projectiveDegreeSectionComparison n d T`
from the free sheaf of rank `projectiveDegreeRank n d` on `T` (one generator for each basis
vector of the degree-`d` forms, `degreeCoordinates`) to the pushforward along
`ℙⁿ_ℂ ×_ℂ T ⟶ T` of the pulled-back twist `𝒪(d)` is an isomorphism.

Scope: the body combines the computation of `H⁰(ℙⁿ_ℂ, 𝒪(d))` over the point with flat base change of
the pushforward along `T ⟶ Spec ℂ` (Stacks Tag 02KH, degree zero). Base-change compatibility is
carried by the statement holding for every `T`: the comparison at `T'` is the comparison of the same
name, with no extra hypothesis. Negative twists and higher cohomology are not claimed.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Hilbert

/-- The pushforward of `𝒪(d)` from `ℙⁿ × T` to `T` is free on the degree-`d` monomials, through the
comparison map evaluating each basis form, for every scheme `T` over `ℂ`. Source: Stacks Project,
Tag 01XT (Lemma 30.8.1; any ring, the case `q = 0`, `d ≥ 0`), applied to `Γ(U, 𝒪_T)` for each affine
open `U` of `T`; the affine opens form a basis of `T` and both sides are sheaves on `T`. -/
theorem projectiveDegreeSectionComparison_isIso (n d : ℕ) (T : Over (Spec ↧ℂ)) :
    IsIso (projectiveDegreeSectionComparison n d T) :=
  projectiveDegreeSectionComparison_isIso_aux n d T

example (n d : ℕ) : IsIso (projectiveDegreeSectionComparison n d (Over.mk (𝟙 (Spec ↧ℂ)))) :=
  projectiveDegreeSectionComparison_isIso n d _

#print axioms projectiveDegreeSectionComparison_isIso

end HodgeLean.Foundations.Library.Hilbert
