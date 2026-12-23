module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs

/-!
# First-order translation derivatives

The predicate that a function on the sections over an open is the first-order
derivative of right translation by the dual-number point of a tangent vector
at the identity. The affine trivialization of Kähler differentials and the
translation-coordinate form of the derivation presheaf are both stated with it.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie tangentPoint epsilonSection)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "t" => SquareZero.toBase k k

/-- `δ` is the first-order derivative on the open `W` of right translation by
the dual-number point `tangentPoint X G v`. On the split thickening
`X ×_k Spec (k ⊕ k)`, the preimage of `W` under the projection lies in its
preimage under the translation, and the translation sends each section `f`
over `W` to `f + ε · δ f`, with `ε` the dual-number generator.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(two liftings to a square-zero extension differ by a derivation, checked
against source). -/
def IsTranslationDerivative (X : Over B) (G : RelativeGroupLaw k X.hom) (v : Lie X G)
    (W : X.left.Opens) (δ : Γ(X.left, W) → Γ(X.left, W)) : Prop :=
  ∃ hW : (pullback.fst X.hom t) ⁻¹ᵁ W ≤
      G.mulRight t ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ ⁻¹ᵁ W,
    ∀ f : Γ(X.left, W),
      ((G.mulRight t ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩).appLE W
          ((pullback.fst X.hom t) ⁻¹ᵁ W) hW).hom f =
        ((pullback.fst X.hom t).app W).hom f +
          epsilonSection X ((pullback.fst X.hom t) ⁻¹ᵁ W) *
            ((pullback.fst X.hom t).app W).hom (δ f)

/-- A translation derivative carries the inclusion of preimages. -/
example (X : Over B) (G : RelativeGroupLaw k X.hom) (v : Lie X G) (W : X.left.Opens)
    (δ : Γ(X.left, W) → Γ(X.left, W)) (h : IsTranslationDerivative X G v W δ) :
    (pullback.fst X.hom t) ⁻¹ᵁ W ≤
      G.mulRight t ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ ⁻¹ᵁ W :=
  h.fst

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
