module

public import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
public import HodgeLean.Foundations.Library.BaseChange.PushforwardSections

/-! # The graded section map of a closed subscheme of `ℙⁿ_R`

For a commutative ring `R` and a closed immersion `ι : Z ⟶ ℙⁿ_R = Proj R[x₀, …, xₙ]`,
`gradedTwistSectionMap ι d` is the `R`-linear map from the degree-`d` forms to the global sections
of `O_Z(d) = ι^* O(d)` (`QuotientTwistComparison.restrictedTwist`), the `R`-action on sections being
the one through `Z ⟶ Spec R`: a form `p` goes to its glued section of `O(d)` on `ℙⁿ_R`
(`ProjectiveTwistSections.polynomialTwistingSectionLinear`), pulled back to `Z` by the unit of
`ι^* ⊣ ι_*`. Its kernel and its surjectivity in high degree are the statements of
`GradedTwistSections`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}

/-- Sections of a pushforward over the whole space are the sections over the whole source, with
the base action through the composite structure morphism.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.1, definition of the direct image
sheaf `f_* F (V) = F (f⁻¹ V)` (citation not checked against the text). -/
def gradedTwistPushforwardTopEquiv {X Y : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Spec (.of R))
    (M : X.Modules) :
    sectionModuleOverBase f ((pushforward g).obj M) ⊤ ≃ₗ[R] sectionModuleOverBase (g ≫ f) M ⊤ :=
  (pushforwardSectionsEquiv g f M ⊤).trans
    ((toOModulePresheaf (g ≫ f) M).resEq (Scheme.Hom.preimage_top g))

example {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (M : X.Modules) :
    sectionModuleOverBase f ((pushforward (𝟙 X)).obj M) ⊤ ≃ₗ[R]
      sectionModuleOverBase (𝟙 X ≫ f) M ⊤ :=
  gradedTwistPushforwardTopEquiv (𝟙 X) f M

/-- The graded section map `R[x₀, …, xₙ]_d → Γ(Z, O_Z(d))` of a closed subscheme `ι : Z ⟶ ℙⁿ_R`: the
glued section of `O(d)` defined by a form, pulled back to `Z`. Source: Hartshorne, Algebraic
Geometry, GTM 52 (1977), §II.5, the map `S → Γ_*(O_X)` before Prop. 5.13 and Ex. 5.9 (citation not
checked against the text); Stacks Project, Tag 01XT (Lemma 30.8.1) for the degree-`d` sections on
`ℙⁿ_R` (as in `projectiveTwistSectionEquiv`). -/
def gradedTwistSectionMap (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) (d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) R d →ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (QuotientTwistComparison.restrictedTwist ι d) ⊤ :=
  (gradedTwistPushforwardTopEquiv ι (ProjSpace.π R n)
      (QuotientTwistComparison.restrictedTwist ι d)).toLinearMap ∘ₗ
    ((toOModulePresheafHom (ProjSpace.π R n)
        ((pullbackPushforwardAdjunction ι).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d))).app ⊤ ∘ₗ
      ProjectiveTwistSections.polynomialTwistingSectionLinear R n d)

example (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) (d : ℕ) :
    gradedTwistSectionMap ι d 0 = 0 :=
  map_zero _

/-- The graded section map sends a form to the pullback of its glued section of `O(d)`. -/
theorem gradedTwistSectionMap_apply (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R))
    (d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    gradedTwistSectionMap ι d p =
      gradedTwistPushforwardTopEquiv ι (ProjSpace.π R n)
        (QuotientTwistComparison.restrictedTwist ι d)
        (((pullbackPushforwardAdjunction ι).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤
          (ProjSpace.polynomialTwistingSection R n d p)) :=
  rfl

#print axioms gradedTwistPushforwardTopEquiv
#print axioms gradedTwistSectionMap

end HodgeLean.Foundations.Library.Hilbert
