module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections

@[expose] public section

/-! # The graded section map of a projective subscheme

For an ideal sheaf `J` on `ℙⁿ_S`, with subscheme `Z`, the degree-`d` forms with coefficients
in `Γ(S)` map `Γ(S)`-linearly to the sections of `O_Z(d)` pushed forward to `S`. A monomial
goes to the restriction to `Z` of the section of `O(d)` on `ℙⁿ_ℂ` that it defines, and a
coefficient acts through the structure map of `S`. The map is defined for every base `S`;
its kernel is described in `ProjectiveGradedSectionMap`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The restriction to the subscheme of the section of `O(d)` defined by a complex form. Source: Stacks Project (2026),
Tag 0AG2, Equation 27.9.0.2 (checked against source); Hartshorne, Algebraic Geometry (1977), §II.5, the map from S to
Γ_*(O_X) (citation not checked against the text). -/
def projectiveFormSection (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ)
    (q : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    Γ(projectiveFlatteningSections n J d, ⊤) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction
      (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom)).unit.app
      (projectiveDegreeTwist n d)).app ⊤).hom (ProjSpace.polynomialTwistingSection ℂ n d q)

/-- The `Γ(S)`-linear map from degree-`d` forms to the sections of `O_Z(d)` over `S`: a form `∑ c_m X^m` goes to
`∑ c_m • (X^m restricted to Z)`. Source: Stacks Project (2026), Tag 0AG2, Equation 27.9.0.2 (checked against source);
Hartshorne, Algebraic Geometry (1977), §II.5, the map from S to Γ_*(O_X) (citation not checked against the text). -/
def projectiveGradedSectionMap (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d →ₗ[Γ(S.left, ⊤)]
      Γ(projectiveFlatteningSections n J d, ⊤) :=
  ((MvPolynomial.basisMonomials (Fin (n + 1)) Γ(S.left, ⊤)).constr Γ(S.left, ⊤)
    fun m => projectiveFormSection n J d
      ⟨MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : ℂ)),
        MvPolynomial.homogeneousComponent_mem d _⟩).comp
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d).subtype

example (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) :
    projectiveGradedSectionMap n J d 0 = 0 :=
  map_zero _

#print axioms projectiveFormSection
#print axioms projectiveGradedSectionMap

end HodgeLean.Foundations.Library.Hilbert
